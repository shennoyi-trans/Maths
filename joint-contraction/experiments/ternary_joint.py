"""Exhaust open path routings modulo three with two joint boundary reads."""
from itertools import permutations, product
from collections import Counter
from hashlib import sha256
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parents[1]


def check(k):
    # External targets k,k+1. Interior labels 0..k-1 in path order.
    stats = Counter(legal=0,independent=0,disjoint=0,diagonal=0,equality=0)
    for j in range(1,k):
        paths = [[k,*range(j)], [k+1,*range(j,k)]]
        edges = [(a,b) for p in paths for a,b in zip(p,p[1:])]
        entries = [p[-1] for p in paths]
        for perm in permutations(range(k)):
            rows = [edges[t] for t in perm]
            if any(i in r for i,r in enumerate(rows)):
                continue
            exits = [perm.index(0),perm.index(j)]
            stats['legal'] += 1
            adj = [set() for _ in rows]
            for v,pair in enumerate(rows):
                for t in pair:
                    if t<k:
                        adj[v].add(t)
                        adj[t].add(v)
            a,b = entries
            c,d = exits
            if b in adj[a] or d in adj[c]:
                continue
            stats['independent'] += 1
            stats['disjoint'] += int(len({a,b,c,d})==4)
            # Signed independent sets with the two boundary bit pairs fixed.
            base = [[0]*4 for _ in range(4)]
            for x in range(1<<k):
                if any((x>>v&1) and any(x>>t&1 for t in adj[v]) for v in range(k)):
                    continue
                u = (x>>a&1)+2*(x>>b&1)
                v = (x>>c&1)+2*(x>>d&1)
                base[u][v] += (-1)**x.bit_count()
            # Compute W explicitly, also testing an exchange of outputs.
            w = [[sum(base[u][v] for u in range(4) if not u&y
                      for v in range(4) if not v&t)%3 for t in range(4)] for y in range(4)]
            for flip in (False,True):
                order = [0,2,1,3] if flip else list(range(4))
                if all(bool(w[i][l]) == (l==order[i]) for i,l in product(range(4),repeat=2)):
                    stats['diagonal'] += 1
                    assert len({a,b,c,d})==4
                    if len({w[i][order[i]] for i in range(4)})==1:
                        stats['equality'] += 1
    return dict(k=k,**stats)


if __name__=='__main__':
    assert __debug__
    data=[check(k) for k in range(2,8)]
    print(data)
    (ROOT/'results/ternary_joint.json').write_text(json.dumps(dict(data=data,
        source=sha256(Path(__file__).read_bytes()).hexdigest()),indent=2)+'\n',encoding='utf8')
