"""Exact spanning-tree minima for 3-connected graphs on 4 through 12 vertices."""
import hashlib
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def graph(n, pairs):
    adj = [0] * n
    for x, y in pairs:
        adj[x] |= 1 << y
        adj[y] |= 1 << x
    return tuple(adj)


def edges(adj):
    return [(x, y) for y in range(len(adj)) for x in range(y) if adj[x] >> y & 1]


def decode(line):
    raw = line.removeprefix(">>graph6<<")
    n = ord(raw[0])-63
    bits = ''.join(format(ord(char)-63, '06b') for char in raw[1:])
    pairs = [(x, y) for y in range(n) for x in range(y)]
    assert 0 <= len(bits)-len(pairs) < 6 and '1' not in bits[len(pairs):]
    return graph(n, [pair for pair, b in zip(pairs, bits) if b == '1'])


def tree_count(adj):
    # Kirchhoff cofactor, using exact fraction-free elimination.
    k = len(adj)-1
    a = [[adj[i].bit_count() if i == j else -(adj[i] >> j & 1)
          for j in range(k)] for i in range(k)]
    prev = 1
    for p in range(k-1):
        pivot = a[p][p]
        assert pivot > 0  # connected graph gives a positive definite cofactor
        for i in range(p+1,k):
            for j in range(p+1,k):
                value = pivot*a[i][j]-a[i][p]*a[p][j]
                assert value % prev == 0
                a[i][j] = value//prev
        prev = pivot
    return a[-1][-1]


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask ^= bit


def connected(adj, mask):
    if not mask:
        return False
    reached = 0
    pending = mask & -mask
    while pending:
        reached |= pending
        nxt = 0
        for v in members(pending):
            nxt |= adj[v]
        pending = nxt & mask & ~reached
    return reached == mask


def planar(adj):
    # In a 3-connected plane graph the facial cycles are exactly the induced
    # nonseparating cycles. Conversely these tests exhibit a closed surface
    # with Euler characteristic 2. See the accompanying mathematical note.
    n = len(adj)
    full = (1 << n)-1
    face_count = 0
    incidence = {e: 0 for e in edges(adj)}
    link_edges = [[] for _ in adj]
    for face in range(1, full):
        if face.bit_count() < 3:
            continue
        verts = list(members(face))
        if any((adj[v] & face).bit_count() != 2 for v in verts):
            continue
        if not connected(adj,face) or not connected(adj, full ^ face):
            continue
        face_count += 1
        for v in verts:
            near = list(members(adj[v] & face))
            link_edges[v].append(tuple(near))
            for w in near:
                if v < w:
                    incidence[v,w] += 1
    if n-len(incidence)+face_count != 2 or any(i != 2 for i in incidence.values()):
        return False
    return all(connected(graph(n,link_edges[v]), adj[v]) for v in range(n))


def catalogue():
    grouped = {n: [] for n in range(4,13)}
    for n in grouped:
        grouped[n].append(("wheel",graph(n, [(0,i) for i in range(1,n)] +
                    [(i,1+i%(n-1)) for i in range(1,n)])))
        if n >= 6:
            grouped[n].append(("complete bipartite",graph(n, itertools.product(range(3),range(3,n)))))
    grouped[6].append(("triangular prism",graph(6,[(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)])))
    for row in json.loads((ROOT/'catalogue.json').read_text()):
        raw = (ROOT/'data'/row['name']).read_bytes()
        assert hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest() == row['sha']
        lines = raw.decode('ascii').splitlines()
        assert len(lines) == row['count']
        _,order,size,_ = row['name'].split('-')
        for i,line in enumerate(lines,1):
            adj = decode(line)
            assert len(adj) == int(order) and len(edges(adj)) == int(size)
            grouped[len(adj)].append((row['name']+'#'+str(i),adj))
    return grouped


def study(n, records):
    ranked = sorted((tree_count(g),label,g) for label,g in records)
    least = ranked[0][0]
    winners = [(label,planar(g),edges(g)) for trees,label,g in ranked if trees == least]
    assert all(result for _,result,_ in winners)
    if n == 4:
        return dict(n=n,graphs=len(records),least=least,winners=winners,nonplanar=None)
    if n == 5:
        # K5 is the only simple nonplanar graph on five vertices.
        complete = graph(5,itertools.combinations(range(5),2))
        assert not planar(complete)
        return dict(n=n,graphs=len(records),least=least,winners=winners,nonplanar=tree_count(complete))
    for trees,label,g in ranked:
        if not planar(g):
            upper = trees
            witness = (label,edges(g))
            break
    # For a missing edge xy, tau(G+xy)/tau(G) = 1+R(x,y);
    # R(x,y) >= 1/deg(x)+1/deg(y) >= 2/(n-2).
    # Explore every strict supergraph which can match or improve upper.
    seen = set()
    def explore(g, value, origin):
        nonlocal upper,witness
        if value*(n) > upper*(n-2):
            return
        for x,y in itertools.combinations(range(n),2):
            if g[x] >> y & 1:
                continue
            if value*(1+Fraction(1,g[x].bit_count())+Fraction(1,g[y].bit_count())) > upper:
                continue
            adj = list(g)
            adj[x] |= 1 << y
            adj[y] |= 1 << x
            h = tuple(adj)
            if h in seen:
                continue
            seen.add(h)
            c = tree_count(h)
            if c > upper:
                continue
            if not planar(h):
                if c < upper:
                    upper,witness = c,(origin,edges(h))
            else:
                explore(h,c,origin)
    for c,label,g in ranked:
        if c*n > upper*(n-2):
            break
        explore(g,c,label)
    return dict(n=n,graphs=len(records),least=least,winners=winners,
                nonplanar=upper,nonplanar_witness=witness,extensions_tested=len(seen))


if __name__ == "__main__":
    result = []
    for n,records in catalogue().items():
        row = study(n,records)
        result.append(row)
        print(n,len(records),row['least'],len(row['winners']),row['nonplanar'],row.get('extensions_tested',0),flush=True)
    if len(sys.argv) == 2:
        Path(sys.argv[1]).write_text(json.dumps(result,indent=2)+'\n')
