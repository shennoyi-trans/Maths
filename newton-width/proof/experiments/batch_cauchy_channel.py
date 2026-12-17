"""Exact Smith valuations of a Boolean Cauchy evaluation channel modulo 2**P.

Finite-size diagnostic, not a complexity bound. No floating point arithmetic.
"""
from pathlib import Path
import argparse, json, itertools


def v2(x, precision):
    x %= 1 << precision
    return precision if not x else (x & -x).bit_length()-1


def smith_valuations_mod(matrix, precision):
    modulus = 1 << precision
    a = [list(row) for row in matrix]
    m, n = len(a), len(a[0])
    out=[]
    for k in range(min(m,n)):
        e, r, c = min((v2(a[i][j], precision), i, j)
                      for i in range(k,m) for j in range(k,n))
        if e == precision:
            return out + [precision]*(min(m,n)-k)
        a[k], a[r] = a[r], a[k]
        for row in a:
            row[k], row[c] = row[c], row[k]
        inv = pow(a[k][k] >> e, -1, modulus)
        a[k] = [(x*inv) % modulus for x in a[k]]
        assert a[k][k] == 1 << e
        for i in range(k+1,m):
            factor=a[i][k] >> e
            a[i]=[(x-factor*y)%modulus for x,y in zip(a[i],a[k])]
            assert a[i][k] == 0
        # The remaining first row can be cleared by column operations.
        # Below this row the pivot column is zero, so the trailing block is unchanged.
        out.append(e)
    assert out == sorted(out)
    return out


def channel(n, precision, shift=1, spacing=2, scale=2):
    modulus=1 << precision
    w=[[scale*pow(shift+spacing*(i-j),-1,modulus)%modulus
        for j in range(n)] for i in range(n)]
    a=[[0]*(1<<n) for _ in range(1<<n)]
    for x in range(1<<n):
        rowforms=[sum(w[i][j] for j in range(n) if x>>j&1)%modulus
                  for i in range(n)]
        a[0][x]=1
        for subset in range(1,1<<n):
            bit=subset & -subset
            a[subset][x]=a[subset^bit][x]*rowforms[bit.bit_length()-1]%modulus
    return a


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--max-n',type=int,default=7)
    args=parser.parse_args()
    checks=0
    # Test the modular elimination against SymPy's integral Smith form.
    from sympy import Matrix, ZZ
    from sympy.matrices.normalforms import smith_normal_form
    import random
    rng=random.Random(20261029)
    for n in range(1,8):
        for _ in range(12):
            a=[[rng.randrange(-40,41) for j in range(n)] for i in range(n)]
            d=smith_normal_form(Matrix(a),domain=ZZ)
            want=sorted(v2(int(d[i,i]),32) for i in range(n))
            assert smith_valuations_mod(a,32)==want
            checks+=1
    cases=[]
    for n in range(1,args.max_n+1):
        e=smith_valuations_mod(channel(n,128),128)
        assert max(e)<128, 'Raise precision to resolve all invariant factors'
        counts={str(p):sum(x<p for x in e) for p in [2,4,8,12,16,24,32,48,64]}
        row={'n':n,'dimension':1<<n,'smith_exponents':e,'retained_counts':counts}
        cases.append(row)
        print(json.dumps({'n':n,'min':min(e),'max':max(e),'counts':counts}),flush=True)
    root=Path(__file__).resolve().parents[1]
    (root/'results'/'batch_cauchy_channel.json').write_text(json.dumps(
        {'precision':128,'integral_smith_crosschecks':checks,'cases':cases},indent=2),encoding='utf-8')

if __name__=='__main__': main()
