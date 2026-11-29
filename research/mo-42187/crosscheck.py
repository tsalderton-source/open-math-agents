"""Check each close contender with rotation systems and direct tree counting."""
import itertools
import json
from pathlib import Path
from verify import catalogue, edges, members, tree_count, planar, connected

def rotation_planar(g):
    n = len(g)
    near = [list(members(a)) for a in g]
    orders = [[(adj[0],)+p for p in itertools.permutations(adj[1:])] for adj in near]
    # Reverse all rotations together if necessary; opposite orders at vertex 0 pair off.
    orders[0] = [r for r in orders[0] if r[1] < r[-1]]
    m = sum(map(len,near))//2
    for order in itertools.product(*orders):
        successor = {(u,v):(v,around[(i+1)%len(around)])
                     for v,around in enumerate(order) for i,u in enumerate(around)}
        faces = 0
        while successor:
            dart = next(iter(successor))
            while dart in successor:
                dart = successor.pop(dart)
            faces += 1
        if n-m+faces == 2:
            return True
    return False

def direct_tree_count(g):
    n = len(g)
    total = 0
    for selected in itertools.combinations(edges(g),n-1):
        parent = list(range(n))
        def root(v):
            while parent[v] != v:
                v = parent[v]
            return v
        for x,y in selected:
            a,b = root(x),root(y)
            if a == b:
                break
            parent[a] = b
        else:
            total += 1
    return total

if __name__ == '__main__':
    rows = json.loads(Path(__file__).with_name('results.json').read_text())
    for row, (n, graphs) in zip(rows,catalogue().items()):
        assert row['n'] == n
        checked = 0
        for name,g in graphs:
            t = tree_count(g)
            if t > (row['nonplanar'] or row['least']):
                continue
            assert all(connected(g, ((1<<n)-1) ^ (1<<i) ^ (1<<j)) for i,j in itertools.combinations(range(n),2))
            assert rotation_planar(g) == planar(g), (n,name,'embedding')
            assert direct_tree_count(g) == t, (n,name,'trees')
            checked += 1
        print(n, checked, 'close contenders verified',flush=True)
