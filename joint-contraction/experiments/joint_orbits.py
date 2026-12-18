"""Exact orbit packing and entropy checks for binary symbols."""
from collections import Counter
from hashlib import sha256
from itertools import product
from math import prod
from pathlib import Path
import json
from joint_scalar import ROOT


def check(a, edges):
    seen = Counter(edges)
    grouped = {}
    for (x,y),n in seen.items():
        grouped.setdefault((x & y,x ^ y),[]).append(n)
    packets = relaxed = 0
    numerator = denominator = 1
    for (base,mask), counts in grouped.items():
        orbit = 1<<mask.bit_count()
        copies = (1<<a)//orbit
        p = (max(counts)+copies-1)//copies
        packets += p
        relaxed += orbit*max(counts)
        # Independent slot verification and minimality.
        stock = Counter((base|(z&mask),base|((~z)&mask)) for z in range(1<<a))
        assert all(p*c>=seen[xy] for xy,c in stock.items())
        assert any((p-1)*c<seen[xy] for xy,c in stock.items())
        mass = sum(counts)
        numerator *= orbit**mass * prod(n**n for n in counts)
        denominator *= mass**mass
    m = len(edges)
    # 2^(m * entropy gain) <= c_*^m
    assert numerator*m**m <= denominator*relaxed**m
    assert relaxed<=packets*(1<<a)
    return relaxed,packets


if __name__=="__main__":
    a = 2
    histogram = Counter()
    for subset in range(1,1<<16):
        edges = [divmod(i,4) for i in range(16) if subset>>i&1]
        c,p = check(a,edges)
        histogram[p]+=1
    repeated = []
    for a in range(1,12):
        b = (1<<a)-1
        c,p = check(a,[(0,b),(b,0)]*3)
        assert c==3*(1<<a)
        repeated.append([a,c//6])
    data = dict(packet_histogram=dict(histogram), repeated_factor=repeated,
                sha256=sha256(Path(__file__).read_bytes()).hexdigest())
    (ROOT/"results/joint_orbits.json").write_text(json.dumps(data,indent=2)+"\n",encoding="utf8")
    print(sum(histogram.values()),repeated[-1])
