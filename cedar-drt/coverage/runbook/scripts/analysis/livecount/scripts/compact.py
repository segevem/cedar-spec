"""A compact summary of agg.py's data: operators per 1000 live nodes and the share of valid policies with a live
getTag/hasTag/containsAll/containsAny/contains, early and late window. Usage: compact.py all_100.jsonl"""
import os, sys
sys.argv = ["x", sys.argv[1]]
exec(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "agg.py")).read().split("out=[]")[0])

ops=[("getTag","GetTag"),("hasTag","HasTag"),("containsAll","ContainsAll"),("containsAny","ContainsAny"),("contains","Contains"),("has rec","has (record)"),("has ent","has (entity)"),("getAttr rec","getAttr (record)"),("record","record"),("ext call","ext call"),("==","Eq"),("if","if")]
for win in [w for w in ["early","late"] if any(r["window"]==w for r in rows)]:
    print("\n",win)
    print("arm | n | nodes/pol/env | envs/pol | "+" | ".join(o[0] for o in ops))
    for a in ARMS:
        v=pool(a,win,'valid'); r=pool(a,win,'rejected'); n=v['inputs']+r.get('inputs',0)
        print(f"{SH[a]} | {n} ({100*v['inputs']/n:.0f}% valid) | {v['cnt']['nodes']/v['units']:.1f} | {v['units']/v['policies_with_env']:.2f} | "+" | ".join(f"{1000*c(v,k)/v['cnt']['nodes']:.3g}" for _,k in ops))
    print("share of valid policies with >=1 live (%):")
    for a in ARMS:
        v=pool(a,win,'valid')
        print(f"{SH[a]} | "+" | ".join(f"{100*v['any'].get(k,0)/v['policies_with_env']:.3g}" for _,k in ops[:5]))
