"""Bounded exhaustive Dawes generation for orders 13 and 14. Python 3.10+."""
import itertools
import json
from pathlib import Path
from verify import catalogue, edges, graph, tree_count, planar

def extensions(g, op):
    n = len(g)
    pairs = edges(g)
    if op == 'D1':
        for e in pairs:
            a,b = e
            base = [f for f in pairs if f != e] + [(a,n),(b,n)]
            for x in range(n):
                if x not in e:
                    yield graph(n+1, base+[(x,n)])
    elif op == 'D2':
        for e,f in itertools.combinations(pairs,2):
            base = [t for t in pairs if t != e and t != f]
            yield graph(n+2, base+[(e[0],n),(e[1],n),(f[0],n+1),(f[1],n+1),(n,n+1)])
    else:
        for t in itertools.combinations(range(n),3):
            yield graph(n+1, pairs+[(x,n) for x in t])

def study_order(n, cap, parents, lower):
    eligible = {}
    counts = {}
    for op, order, factor in [('D1',n-1,2),('D2',n-2,3),('D3',n-1,3)]:
        counts[op] = 0
        if factor*lower[order] > cap:
            continue
        for score, name, g in parents[order]:
            if factor*score > cap:
                break
            for i,h in enumerate(extensions(g,op),1):
                counts[op] += 1
                value = tree_count(h)
                assert value >= factor*score
                if value <= cap:
                    eligible.setdefault(h,(value,op+' '+name+' '+str(i)))
    ordered = sorted((v,name,g) for g,(v,name) in eligible.items())
    best = {}
    classified = []
    for value,name,g in ordered:
        if len(best)==2 and value > max(a[0] for a in best.values()):
            break
        kind = 'planar' if planar(g) else 'nonplanar'
        best.setdefault(kind,(value,name,edges(g)))
        classified.append((value,kind,name,edges(g)))
    assert len(best)==2, 'increase the cutoff'
    assert best['planar'][0] < best['nonplanar'][0]
    assert n*best['planar'][0] > (n-2)*best['nonplanar'][0], 'supergraph gap needs further checking'
    return best, classified, counts, ordered

if __name__ == '__main__':
    parents = {n: sorted((tree_count(g),name,g) for name,g in gs)
               for n, gs in catalogue().items() if n in [11,12]}
    lower = {n: gs[0][0] for n,gs in parents.items()}
    output = []
    for n,cap in [(13,19500),(14,29000)]:
        best,classified,counts,ordered = study_order(n,cap,parents,lower)
        # The next call uses this list only if its bound certifies completeness.
        lower[n] = min(x[0] for x in best.values())
        parents[n] = ordered
        if n == 13:
            assert 2*lower[n] > 29000
        output.append(dict(order=n,threshold=cap,minimum=best,counts=counts,classified=classified))
        print(n, {k:v[0] for k,v in best.items()}, counts, 'close candidates', len(classified),flush=True)
    Path(__file__).with_name('extension-results.json').write_text(json.dumps(output,indent=2)+'\n')
