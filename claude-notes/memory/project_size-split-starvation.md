---
name: project_size-split-starvation
description: 2026-12-18 isInRange rarity root cause = floor-0 understatement (getAttrPath outside block) + no retry after failed premise + IpAddrTypes at initSize; likely affects decimal/datetime/duration/records; full write-up ~/pr-stack/ISSUE-size-split-starvation.md
---

Diagnosed on 2026-12-18; nothing is fixed yet. The full write-up, with tables, probes and
artifact paths, is `~/pr-stack/ISSUE-size-split-starvation.md`.

- Derived Cedar generators do produce variadic `isInRange`, but at only ~15% of isIpv4's count.
  Multi-range calls are ~10% of isInRange calls, against the 43% prior. About 100 isInRange per
  120k policies at size 8.
- The rule and its schedule are correct.
- Three causes:
  1. `HasType.floor (.ext .ipAddr)` = 0, because the `getAttrPath` floor is 0 for every type (its
     premise ReachExpr is outside the mutual block). ipaddr at size 0 succeeds 0/400.
  2. A premise that fails after `SizeSplit.draw` drops the whole alternative, with no retry.
  3. `IpAddrTypes` is drawn at initSize, so the range count ignores the remaining size.
- Likely hits decimal, datetime, duration and records too.
- The record ==/if gap is separate: its schedules are already Lub-dependent. Being checked in
  ~/sv3/receq.

**Why:** this is the actual mechanism behind several "rare construct" coverage gaps (see
[[nightly-vs-f-coverage]], [[dead-operand-cause]]). Raising weights won't fix it.

**How to apply:**
- The env-dependent floor fix is close to the schema-table floor the user DECLINED, and runtime
  floors were also declined (see [[floor-tightness]]). Ask the user before choosing a fix.
- The cheap Cedar-side options are: draw IpAddrTypes at the local size, or the favorRequestVars
  isInRange weight stopgap.
