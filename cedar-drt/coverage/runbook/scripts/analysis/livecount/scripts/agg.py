"""Aggregate livecount's JSON lines (one per arm, rep, window) into markdown tables.
Usage: agg.py all_100.jsonl > tables.md
Tables per window (early/late): inputs and nodes per arm; operators per 1000 checked nodes (all nodes, and body nodes
only); share of valid policies with a live node of each operator; getTag detail (guarded/unguarded, live, in
Irrelevant units); rejected inputs; extension functions per 1000 nodes; per-rep spread. "Live" = a node the strict
validator typechecks in some request environment (dead branches are not counted); Irrelevant units are request
environments in which the policy cannot apply."""
import json, sys, collections, math
f=sys.argv[1]
rows=[json.loads(l) for l in open(f)]
ARMS=[]
for r in rows:
    if r["arm"] not in ARMS: ARMS.append(r["arm"])
PREF=["derived-unguided","derived-guided-normalized","derived-hybrid-normalized","hw-guided","hw-unguided","hw-welltyped"]
ARMS=[a for a in PREF if a in ARMS]+[a for a in ARMS if a not in PREF]
SH={a:(a.replace("derived-","d-").replace("-normalized","")) for a in ARMS}
def merge(a,b):
    for k,v in b.items():
        if isinstance(v,dict):
            d=a.setdefault(k,{})
            for kk,vv in v.items(): d[kk]=d.get(kk,0)+vv
        else: a[k]=a.get(k,0)+v
def pool(arm,win,grp,reps=None):
    g={}
    for r in rows:
        if r['arm']==arm and r['window']==win and (reps is None or r['rep'] in reps): merge(g,r[grp])
    return g
OPS=[("literal","literal"),("var","var"),("if","if"),("&&","&&"),("||","||"),("!","Not"),("==","Eq"),("<,<=","Less+LessEq"),("+,-","Add+Sub"),("*","Mul"),("in","In"),("is","is"),("like","like"),("set","set"),("record","record"),
 ("getAttr rec","getAttr (record)"),("getAttr ent","getAttr (entity)"),("has rec","has (record)"),("has ent","has (entity)"),("has a.b","has a.b (extended)"),
 ("contains","Contains"),("containsAll","ContainsAll"),("containsAny","ContainsAny"),("hasTag","HasTag"),("getTag","GetTag"),("ext call","ext call")]
def c(g,key,src="cnt"):
    return sum(g.get(src,{}).get(k,0) for k in key.split("+"))
def body_cnt(g,key):
    return sum(g['cnt'].get(k,0)-g['cnt'].get("I:"+k,0)-g['scope_kinds'].get(k,0) for k in key.split("+"))
out=[]
def P(s=""): print(s)
for win in [w for w in ["early","late"] if any(r["window"]==w for r in rows)]:
    P(f"\n## window: {win}\n")
    P("| arm | inputs | valid inputs | policies (valid) | envs/policy | Irrelevant units | nodes/policy/env (all) | body nodes/S-unit (non-scope) | scope nodes/S-unit |")
    P("|---|---|---|---|---|---|---|---|---|")
    for a in ARMS:
        v=pool(a,win,'valid'); r=pool(a,win,'rejected')
        ni=v['inputs']+r.get('inputs',0)
        body=v['cnt']['nodes']-v['cnt'].get('I:nodes',0)-v['scope_nodes']
        P(f"| {SH[a]} | {ni} | {v['inputs']} ({100*v['inputs']/ni:.1f}%) | {v['policies']} | {v['units']/v['policies_with_env']:.2f} | {100*v['units_irrel']/v['units']:.1f}% | {v['cnt']['nodes']/v['units']:.2f} | {body/v['units_s']:.2f} | {v['scope_nodes']/v['units_s']:.2f} |")
    P("\nPer 1000 checked nodes, ALL nodes of valid inputs (B6 definition; includes scope nodes and truncated Irrelevant units):\n")
    P("| op | "+" | ".join(SH[a] for a in ARMS)+" |"); P("|---|"+"---|"*len(ARMS))
    G={a:pool(a,win,'valid') for a in ARMS}
    for name,key in OPS:
        P(f"| {name} | "+" | ".join(f"{1000*c(G[a],key)/G[a]['cnt']['nodes']:.3g}" for a in ARMS)+" |")
    P("\nPer 1000 BODY nodes (non-scope nodes in Success units only; valid inputs):\n")
    P("| op | "+" | ".join(SH[a] for a in ARMS)+" |"); P("|---|"+"---|"*len(ARMS))
    for name,key in OPS:
        P(f"| {name} | "+" | ".join(f"{1000*body_cnt(G[a],key)/(G[a]['cnt']['nodes']-G[a]['cnt'].get('I:nodes',0)-G[a]['scope_nodes']):.3g}" for a in ARMS)+" |")
    P("\nShare of valid policies with >=1 live node in any env (%), and mean live count per policy per env:\n")
    P("| op | "+" | ".join(SH[a] for a in ARMS)+" |"); P("|---|"+"---|"*len(ARMS))
    for name,key in OPS[5:]+[]:
        if "+" in key or key in("literal","var"): continue
        if name not in ("if","==","record","set","getAttr rec","getAttr ent","has rec","has ent","has a.b","contains","containsAll","containsAny","hasTag","getTag","ext call","like","is","in"): continue
        P(f"| {name} | "+" | ".join(f"{100*G[a]['any'].get(key,0)/G[a]['policies_with_env']:.3g}% / {G[a]['mean'].get(key,0)/G[a]['policies_with_env']:.3g}" for a in ARMS)+" |")
    P("\nShare of valid policies with >=1 live containsAll OR containsAny OR contains / any tag op (hasTag or getTag) are not unioned (not tracked); see rows above.\n")
    P("\ngetTag detail (valid inputs, live): count by class, guarded (syntactic dominance by hasTag on same receiver+key):\n")
    P("| arm | live getTag | in Success units, guarded | S unguarded | in Irrelevant units | I guarded | I unguarded | policies w/ getTag in text (%) |"); P("|---|---|---|---|---|---|---|---|")
    for a in ARMS:
        g=G[a]; k=g['cnt']
        P(f"| {SH[a]} | {k.get('GetTag',0)} | {k.get('getTag:S:guard',0)} | {k.get('getTag:S:unguarded',0)} | {k.get('I:GetTag',0)} | {k.get('getTag:I:guard',0)} | {k.get('getTag:I:unguarded',0)} | {100*g['syn_any'].get('GetTag',0)/g['policies']:.3f}% |")
    P("\nRejected inputs (strict validator rejects the set): live ops in the Success/Irrelevant envs that did typecheck; policy text presence:\n")
    P("| arm | rejected inputs | policies | policies w/ any failing env | live nodes | live getTag | live hasTag | getTag in text of rejected policies (%) | getTag in text of valid policies (%) |"); P("|---|---|---|---|---|---|---|---|---|")
    for a in ARMS:
        r=pool(a,win,'rejected'); v=G[a]
        if r.get('policies',0)==0: P(f"| {SH[a]} | 0 | | | | | | | {100*v['syn_any'].get('GetTag',0)/v['policies']:.3f}% |"); continue
        P(f"| {SH[a]} | {r['inputs']} | {r['policies']} | {r['policies']-r['policies_allenv_ok']} | {r['cnt'].get('nodes',0)} | {r['cnt'].get('GetTag',0)} | {r['cnt'].get('HasTag',0)} | {100*r['syn_any'].get('GetTag',0)/r['policies']:.3f}% | {100*v['syn_any'].get('GetTag',0)/v['policies']:.3f}% |")
    P("\nAll inputs pooled (valid + rejected), live ops per 1000 checked nodes (Success/Irrelevant envs only; failing envs have no typed tree):\n")
    P("| op | "+" | ".join(SH[a] for a in ARMS)+" |"); P("|---|"+"---|"*len(ARMS))
    GA={}
    for a in ARMS:
        x=pool(a,win,'valid'); merge(x,pool(a,win,'rejected')); GA[a]=x
    for name,key in OPS:
        if name in ("getTag","hasTag","containsAll","containsAny","contains","has rec","has ent","record","ext call","==","if"):
            P(f"| {name} | "+" | ".join(f"{1000*c(GA[a],key)/GA[a]['cnt']['nodes']:.3g}" for a in ARMS)+" |")
    P("| (nodes/policy/env) | "+" | ".join(f"{GA[a]['cnt']['nodes']/GA[a]['units']:.2f}" for a in ARMS)+" |")
    P("\ngetTag by policy text: policies with getTag in text among ALL policies; how many of those have a failing env / sit in a rejected input:\n")
    P("| arm | policies | with getTag in text | of which some env FAILS (ill-typed position) | of which in rejected input | share of all policies, ill-typed getTag |"); P("|---|---|---|---|---|---|")
    for a in ARMS:
        v=pool(a,win,'valid'); r=pool(a,win,'rejected'); n=v['policies']+r.get('policies',0)
        t=v['syn_any'].get('GetTag',0)+r.get('syn_any',{}).get('GetTag',0)
        f=v['syn_any'].get('GetTag@fail',0)+r.get('syn_any',{}).get('GetTag@fail',0)
        P(f"| {SH[a]} | {n} | {t} ({100*t/n:.3f}%) | {f} | {r.get('syn_any',{}).get('GetTag',0)} | {100*f/n:.3f}% |")
    P("\nExtension functions per 1000 all nodes (valid):\n")
    names=sorted({k for a in ARMS for k in G[a]['cnt'] if k.startswith('ext:') })
    P("| fn | "+" | ".join(SH[a] for a in ARMS)+" |"); P("|---|"+"---|"*len(ARMS))
    for n in names: P(f"| {n} | "+" | ".join(f"{1000*G[a]['cnt'].get(n,0)/G[a]['cnt']['nodes']:.3g}" for a in ARMS)+" |")
# per-rep spread
P("\n## per-rep spread of per-1000-all-nodes rate (min / median / max over reps)\n")
for win in [w for w in ["early","late"] if any(r["window"]==w for r in rows)]:
    P(f"\n{win}\n"); P("| op | "+" | ".join(SH[a] for a in ARMS)+" |"); P("|---|"+"---|"*len(ARMS))
    for name,key in [o for o in OPS if o[0] in ("getTag","hasTag","containsAll","containsAny","contains","has rec","has ent","record","ext call","==","if")]:
        cells=[]
        for a in ARMS:
            rs=[]
            for r in rows:
                if r['arm']==a and r['window']==win:
                    g=r['valid']; 
                    if g['cnt'].get('nodes',0)>0: rs.append(1000*c(g,key)/g['cnt']['nodes'])
            rs.sort(); cells.append(f"{rs[0]:.3g} / {rs[len(rs)//2]:.3g} / {rs[-1]:.3g}")
        P(f"| {name} | "+" | ".join(cells)+" |")
