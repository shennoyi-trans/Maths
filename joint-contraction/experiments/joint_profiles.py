"""Exact small-integer checks of the block criterion, independent of SAT entries."""
from itertools import combinations
from math import isqrt, comb
from hashlib import sha256
from pathlib import Path
import json


def partitions(prefix, r):
    if len(prefix)==r:
        yield prefix
        return
    for i in range(max(prefix)+2):
        yield from partitions(prefix+(i,),r)


def check(r, weights):
    edges = list(combinations(range(r),2))
    assert len(edges)==len(weights)
    q = [1]*len(edges)
    # Toy budget normalizations. Thresholds use R=2^20.
    Q,P = sum(q),1+sum(weights)
    # Larger grid than required to avoid small-fixture rounding artefacts.
    scale = r**6
    cuts = []
    for qe,w in zip(q,weights):
        b = isqrt((qe*w*scale**2)//(Q*P))
        b += int(b*b*Q*P < qe*w*scale**2)
        assert (b==0 or (b-1)**2*Q*P < qe*w*scale**2) and b*b*Q*P >= qe*w*scale**2
        cuts.append(b)
    best = None
    count = passed = 0
    for labels in partitions((0,),r):
        count += 1
        blocks = [0]*r
        outer = 0
        for (i,j),value in zip(edges,cuts):
            if labels[i]!=labels[j]:
                outer += value
            else:
                blocks[labels[i]] += value
        score = max(64*outer,2*max(blocks))
        passed += int(score<=scale)
        key = (score,outer,max(blocks),labels)
        if best is None or key<best:
            best = key
    return dict(weights=weights,scale=scale,partitions=count,passing=passed,best=best,
                total=sum(cuts),one_block_passes=2*sum(cuts)<=scale)


if __name__=="__main__":
    r = 8
    cases = dict(uniform=[10**6]*comb(r,2),
                 two_blocks=[10**6 if i//4==j//4 else 1 for i,j in combinations(range(r),2)],
                 heavy_pair=[10**6]+[1]*(comb(r,2)-1))
    rows = {k:check(r,w) for k,w in cases.items()}
    assert not rows["uniform"]["passing"]
    assert rows["two_blocks"]["passing"] and not rows["two_blocks"]["one_block_passes"]
    assert rows["heavy_pair"]["one_block_passes"]
    path = Path(__file__).resolve()
    data = dict(status="abstract profile checks",samples=rows,sha256=sha256(path.read_bytes()).hexdigest())
    (path.parents[1]/"results/joint_profiles.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    for name,row in rows.items():
        print(name,row["partitions"],row["passing"],row["best"])
