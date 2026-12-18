"""Zero isolated factors must survive rational normalization and interpolation."""
from connected_digits import run, ROOT
from hashlib import sha256
import json

if __name__=='__main__':
    assert __debug__
    out=[]
    for a,target in ((97277784,-12),(721444248,-34)):
        for p in (1,2,3):
            r=run(a,262152,p)
            assert r['ordinary'][0]==0 and r['disconnected']>0
            assert r['full']==r['value']==target
            out.append(r)
    files=('cycle_digits','connected_digits','zero_ordinary')
    data=dict(cases=out,hashes={k:sha256((ROOT/'experiments'/(k+'.py')).read_bytes()).hexdigest()
                               for k in files})
    (ROOT/'results/zero_ordinary.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print(len(out),[x['full'] for x in out])
