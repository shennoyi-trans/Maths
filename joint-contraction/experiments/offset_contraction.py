"""Independent complete sums at tiny scale for Theorem 6 of signed-balance."""
from destination_lists import wiring, ROOT, MOD, channel, residue
from hashlib import sha256
from itertools import product
from math import prod
from random import Random
import json


def instance(g,t,z,seed):
    sites,pi,tau,_ = wiring(g,1)
    n = len(pi)
    rng = Random(seed)
    signs = [tuple(rng.randrange(2) for _ in range(3)) if seed else (0,1,0) for i in pi]
    W = [[residue(x,MOD) for x in row[:2]] for row in channel(8,t,z)[:2]]
    # Bits of state x encode a single offset in all groups and halves.
    N = 1<<(2*g)
    def factor(j,x,y,r):
        ans = 1
        for A in range(g):
            B = (A+j-1)%g
            for h in (0,1):
                i = 2*A+h
                a,b,c = signs[g*i+j]
                if x>>i&1==a and y>>i&1==b:
                    f = sum(W[h][d]*(r>>(2*B+(d^(j==g-1)))&1) for d in (0,1))
                    ans = ans*(c+(1-2*c)*f)%MOD
        return ans
    layers = [[ [factor(j,x,y,y if j%2==0 and j<g-1 else x)
                  for y in range(N)] for x in range(N)] for j in range(0,g,2)]
    total = 0
    for start in range(N):
        dp = [0]*N
        dp[start] = 1
        for j in range(0,g-1,2):
            new = [0]*N
            for x,v in enumerate(dp):
                if not v:
                    continue
                for y in range(N):
                    w = v*layers[j//2][x][y]%MOD
                    if w:
                        for r in range(N):
                            new[r] += w*factor(j+1,y,r,x)
            dp = [v%MOD for v in new]
        end = ((start&0x55555555)<<1)|((start&0xaaaaaaaa)>>1)
        total += sum(v*layers[-1][x][end] for x,v in enumerate(dp))
    assert n==18
    direct = 0
    for bits in product((0,1),repeat=n):
        v = 1
        for i,(a,b,c) in enumerate(signs):
            if bits[i]==a and bits[tau[i]]==b:
                h = sites[i][2]
                f = sum(W[h][d]*bits[pi[i+g*(d-h)]] for d in range(2))
                v = v*(c+(1-2*c)*f)%MOD
                if not v:
                    break
        direct += v
    assert (direct-total)%MOD == 0
    return dict(g=g,T=t+16*z,seed=seed,signs=signs,W=W,answer=total%MOD)


if __name__=='__main__':
    assert __debug__
    out = dict(tests=[instance(3,t,z,s) for s in [0,941] for t,z in [(0,0),(1,1),(3,-1)]])
    out['hashes']={k:sha256((ROOT/'experiments'/(k+'.py')).read_bytes()).hexdigest()
                   for k in ['offset_contraction','destination_lists','joint_scalar']}
    print([r['answer'] for r in out['tests']])
    (ROOT/'results/offset_contraction.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
