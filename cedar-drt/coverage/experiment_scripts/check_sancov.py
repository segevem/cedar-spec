#!/usr/bin/env python3
"""Count a cargo-fuzz binary's SanitizerCoverage counters per crate.

libFuzzer's feedback is the inline 8-bit counters (section __sancov_cntrs) and, alongside them,
the PC table (section __sancov_pcs: one (pc, flags) pair of u64 per counter). This script reads
the PC table and attributes every PC to the DWARF compile unit that contains it. rustc makes one
compile unit per crate here (cargo-fuzz sets -Ccodegen-units=1), named
`<root file>/@/<crate>.<hash>-cgu.0`, so the compile unit is the rustc invocation that emitted the
code, which is what sancov_wrapper.sh restricts. (Generic code from std or a dependency that is
instantiated in an instrumented crate counts for that crate: it was instrumented there.)

Needs only readelf (binutils).

Usage:
  check_sancov.py BINARY [--top N] [--allow crate1,crate2] [--json OUT]
With --allow, exits 1 if any counter is outside the allowed crates (and prints them).
"""
import argparse, bisect, json, re, struct, subprocess, sys
from collections import Counter


def sections(binary):
    out = subprocess.run(["readelf", "-SW", binary], capture_output=True, text=True, check=True).stdout
    secs = {}
    for m in re.finditer(r"\]\s+(\S+)\s+\S+\s+([0-9a-f]+)\s+([0-9a-f]+)\s+([0-9a-f]+)", out):
        secs[m.group(1)] = (int(m.group(2), 16), int(m.group(3), 16), int(m.group(4), 16))
    return secs


def relative_relocs(binary, lo, hi):
    """R_X86_64_RELATIVE addends for addresses in [lo, hi) (PIE binaries may keep the PC table
    values only in .rela.dyn)."""
    out = subprocess.run(["readelf", "-rW", binary], capture_output=True, text=True, check=True).stdout
    rel = {}
    for line in out.splitlines():
        p = line.split()
        if len(p) >= 4 and p[2] == "R_X86_64_RELATIVE":
            off = int(p[0], 16)
            if lo <= off < hi:
                rel[off] = int(p[3], 16)
    return rel


def pc_table(binary):
    secs = sections(binary)
    if "__sancov_pcs" not in secs:
        return [], 0
    addr, foff, size = secs["__sancov_pcs"]
    ncntrs = secs.get("__sancov_cntrs", (0, 0, 0))[2]
    with open(binary, "rb") as f:
        f.seek(foff)
        data = f.read(size)
    pcs = [struct.unpack_from("<Q", data, i)[0] for i in range(0, size, 16)]
    if pcs and sum(1 for p in pcs[:1000] if p == 0) > 500:
        rel = relative_relocs(binary, addr, addr + size)
        pcs = [rel.get(addr + 16 * i, p) for i, p in enumerate(pcs)]
    return pcs, ncntrs


def compile_units(binary):
    """[(lo, hi, crate)] address ranges of every DWARF compile unit."""
    rng = {}
    out = subprocess.run(["readelf", "-wR", binary], capture_output=True, text=True).stdout
    for line in out.splitlines():
        p = line.split()
        if len(p) == 3 and re.fullmatch(r"[0-9a-f]{8,}", p[0]) and re.fullmatch(r"[0-9a-f]+", p[1]):
            rng.setdefault(int(p[0], 16), []).append((int(p[1], 16), int(p[2], 16)))
    info = subprocess.run(["readelf", "-wi", "--dwarf-depth=1", binary], capture_output=True, text=True).stdout
    cus, cur = [], None
    for line in info.splitlines():
        if "DW_TAG_compile_unit" in line:
            if cur:
                cus.append(cur)
            cur = {}
        elif cur is not None:
            m = re.search(r"DW_AT_(name|low_pc|high_pc|ranges)\s*:\s*(.*)$", line)
            if m:
                cur[m.group(1)] = m.group(2).strip()
    if cur:
        cus.append(cur)
    spans = []
    for cu in cus:
        name = cu.get("name", "?")
        name = re.sub(r"^\(indirect (line )?string, offset: 0x[0-9a-f]+\):\s*", "", name)
        if "/@/" in name:
            crate = name.split("/@/")[1].split(".")[0]
        else:
            crate = "C:" + name.rsplit("/", 1)[-1]
        low = int(cu["low_pc"], 16) if "low_pc" in cu and cu["low_pc"].startswith("0x") else 0
        if "ranges" in cu:
            for b, e in rng.get(int(cu["ranges"], 16), []):
                spans.append((b, e, crate))  # readelf prints absolute addresses
        elif "high_pc" in cu:
            hp = cu["high_pc"]
            hi = int(hp, 16) if hp.startswith("0x") else low + int(hp.split()[0])
            if hi < low:
                hi = low + hi
            spans.append((low, hi, crate))
    spans = [s for s in spans if s[1] > s[0] and s[0] > 0]
    spans.sort()
    return spans


def attribute(binary):
    pcs, ncntrs = pc_table(binary)
    spans = compile_units(binary)
    los = [s[0] for s in spans]
    by = Counter()
    for pc in pcs:
        i = bisect.bisect_right(los, pc) - 1
        if i >= 0 and spans[i][0] <= pc < spans[i][1]:
            by[spans[i][2]] += 1
        else:
            by["<no debug info>"] += 1
    return len(pcs), ncntrs, by


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    ap.add_argument("--top", type=int, default=10)
    ap.add_argument("--allow", default="")
    ap.add_argument("--json")
    a = ap.parse_args()
    npcs, ncntrs, by = attribute(a.binary)
    print(f"{a.binary}\n  pc-table entries: {npcs}   __sancov_cntrs bytes: {ncntrs}   crates: {len(by)}")
    for crate, n in by.most_common(a.top):
        print(f"  {n:>8}  {100.0 * n / max(npcs, 1):5.1f}%  {crate}")
    rest = sum(n for _, n in by.most_common()[a.top:])
    if rest:
        print(f"  {rest:>8}  {100.0 * rest / max(npcs, 1):5.1f}%  ({len(by) - a.top} more crates)")
    rc = 0
    if a.allow:
        allow = set(a.allow.replace(",", " ").split())
        bad = {c: n for c, n in by.items() if c not in allow}
        if bad:
            rc = 1
            print(f"  NOT ALLOWED: {sum(bad.values())} counters in {sorted(bad)}")
        else:
            print(f"  OK: all {npcs} counters in {sorted(allow)}")
    if a.json:
        with open(a.json, "w") as f:
            json.dump({"binary": a.binary, "pc_table_entries": npcs, "counters": ncntrs,
                       "by_crate": dict(by.most_common()), "allowed": a.allow or None,
                       "ok": rc == 0}, f, indent=1)
    sys.exit(rc)


if __name__ == "__main__":
    main()
