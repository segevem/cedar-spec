import re, sys, glob, ast, collections
d = sys.argv[1]
rows = collections.defaultdict(lambda: collections.Counter())
for f in glob.glob(f"{d}/*.txt"):
    t = open(f).read()
    m = re.search(r"^mode=(\S+) size=(\d+) attempts=(\d+) schemas=(\d+) policies=(\d+) rust_valid=(\d+) undecodable=(\d+).*timeouts=(\d+)", t, re.M)
    if not m: continue
    k = (m[1], int(m[2])); r = rows[k]
    for n, v in zip(["attempts","schemas","policies","valid","undec","timeouts"], [m[3],m[4],m[5],m[6],m[7],m[8]]): r[n] += int(v)
    ext = ast.literal_eval(re.search(r"^ext_calls=(.*)$", t, re.M)[1])
    pc = ast.literal_eval(re.search(r"^policies_containing=(.*)$", t, re.M)[1])
    r["ip"] += ext.get("ip", 0); r["isIpv4"] += ext.get("isIpv4", 0); r["unaryIp"] += sum(ext.get(x,0) for x in ["isIpv4","isIpv6","isLoopback","isMulticast"])
    r["pol_iir"] += pc.get("isInRange", 0)
    for line in re.findall(r"^IIR_CALL arity=(\d+) shaped=(\w+)", t, re.M):
        r[f"{'live' if line[1]=='true' else 'dead'}_a{line[0]}"] += 1
for k in sorted(rows):
    r = rows[k]
    print(k, dict(r))
