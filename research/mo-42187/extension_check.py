"""Independent certification of the low-count Dawes candidates, up to graph isomorphism."""
import json
from collections import defaultdict
from pathlib import Path
from crosscheck import direct_tree_count,rotation_planar
from verify import graph

def isomorphic(a,b):
    n = len(a)
    da = [v.bit_count() for v in a]
    db = [v.bit_count() for v in b]
    signatures = lambda g,ds: [(ds[v],tuple(sorted(ds[j] for j in range(n) if g[v]>>j&1))) for v in range(n)]
    sa,sb = signatures(a,da),signatures(b,db)
    if sorted(sa) != sorted(sb):
        return False
    mapping = {}
    def match(free):
        if not free:
            return True
        options = [(sum(1<<w for w in range(n) if free>>w&1 and sb[w] == sa[v]
                        and all((a[v]>>p&1)==(b[w]>>q&1) for p,q in mapping.items())),v)
                   for v in range(n) if v not in mapping]
        allowed,v = min(options,key=lambda t:t[0].bit_count())
        while allowed:
            pick = allowed & -allowed
            mapping[v] = pick.bit_length()-1
            if match(free^pick):
                return True
            del mapping[v]
            allowed ^= pick
        return False
    return match((1<<n)-1)

if __name__=='__main__':
    orders = json.loads(Path(__file__).with_name('extension-results.json').read_text())
    for row in orders:
        n = row['order']
        classes = defaultdict(list)
        for value,kind,name,pairs in row['classified']:
            g = graph(n,pairs)
            for ref,expected in classes[value]:
                if isomorphic(g,ref):
                    assert kind == expected
                    break
            else:
                assert rotation_planar(g) == (kind == 'planar')
                assert direct_tree_count(g) == value
                classes[value].append((g,kind))
        least = row['minimum']['planar'][0]
        assert len(classes[least]) == 1
        print(n, sum(map(len,classes.values())), 'distinct close classes independently verified; unique planar minimiser',flush=True)
