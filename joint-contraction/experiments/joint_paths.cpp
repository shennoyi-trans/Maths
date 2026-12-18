// Enumerate the two open target paths. Bit i names internal site i.
// Example: g++ -O3 -std=c++17 experiments/joint_paths.cpp -o tmp/joint_paths.exe
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

int pc(int x) {return __builtin_popcount((unsigned)x);}
int low(int x) {return __builtin_ctz((unsigned)x);}
struct Search {
    int k,kind,j,full,ea,eb,za,zb,bd,bits[4],to[16],edge[16],nb[16];
    uint64_t partial=0,leaves=0,single=0,match[2]={};
    int poly(int s) {
        if(!s) return 1;
        int i=low(s);
        s&=s-1;
        return poly(s)-poly(s&~nb[i]);
    }
    void check(int z,int priv[4]){
        ++leaves;
        int r=poly(z);
        if(r%3==0) return;
        for(int i=0;i<4;++i)
            if((poly(z|priv[i])+r)%3) return;
        ++single;
        int choices=3;
        for(int s : {3,12,5,9,6,10,7,11,13,14,15}) {
            int rem=full^bd;
            for(int i=0;i<4;++i)
                if(!(s>>i&1)) rem&=~nb[bits[i]];
            int a=poly(rem);
            for(int f=0;f<2;++f) {
                int b=(s&3), c=s>>2;
                if(f)c=((c&1)<<1)|(c>>1);
                // Turning off two ends of a matched pair gives one extra -1.
                if((a-((pc(b&c)+pc(s))%2?-r:r))%3)choices&=~(1<<f);
            }
            if(!choices)return;
        }
        for(int f=0;f<2;++f)if(choices>>f&1){
            {
                cout<<"{\"witness\":["<<k<<","<<kind<<","<<j<<","<<f<<"],\"rows\":[";
                for(int i=0;i<k;++i)cout<<(i?",":"")<<to[i];
                cout<<"]}"<<endl;
            }
            ++match[f];
        }
    }
    void finish(int open,int free,int z,int priv[4]){
        if(!open){check(z,priv);return;}
        int i=low(open);
        for(int l=free;l;l&=l-1){
            int e=low(l), t=edge[e];
            if(t>>i&1)continue;
            int a=low(t), b=low(t&(t-1));
            int x=nb[i],y=nb[a],w=nb[b];
            nb[i]|=t;nb[a]|=1<<i;nb[b]|=1<<i;
            to[i]=t;
            finish(open^(1<<i),free^(1<<e),z,priv);
            nb[i]=x;nb[a]=y;nb[b]=w;
        }
    }
    void filter(int open,int free){
        ++partial;
        fill(nb,nb+k,0);
        for(int l=full^open;l;l&=l-1){
            int i=low(l);
            nb[i]|=to[i]&full;
            for(int t=to[i]&full;t;t&=t-1)nb[low(t)]|=1<<i;
        }
        int z=full^bd,priv[4];
        for(int i=0;i<4;++i){
            z&=~nb[bits[i]];
            priv[i]=nb[bits[i]];
            for(int a=0;a<4;++a)if(a!=i)priv[i]&=~nb[bits[a]];
            if(!priv[i])return;
        }
        if(pc(z)==1)return;
        for(int p:priv)if(pc(p)==1){
            int v=low(p);
            if(!(nb[v]&z)&&!(open>>v&1)&&!(open&z))return;
        }
        finish(open,free,z,priv);
    }
    void alloc(int open,int free,int hit){
        if(!hit){filter(open,free);return;}
        int e=low(hit);
        for(int l=open&~edge[e];l;l&=l-1){
            int i=low(l);
            to[i]=edge[e];
            alloc(open^(1<<i),free^(1<<e),hit^(1<<e));
        }
    }
    void entries(int open,int free,int clean){
        if(open&bd){
            int i=low(open&bd);
            for(int l=clean;l;l&=l-1){
                int e=low(l);
                to[i]=edge[e];
                entries(open^(1<<i),free^(1<<e),clean^(1<<e));
            }
        } else alloc(open,free,free^clean);
    }
    void paths(){
        vector<vector<int>>paths(2);
        paths[0].push_back(k);
        for(int i=0;i<j;++i)paths[0].push_back(i);
        paths[kind?0:1].push_back(k+1);
        for(int i=j;i<k;++i)paths[1].push_back(i);
        int ne=0;
        for(auto &p:paths)for(size_t i=1;i<p.size();++i){
            edge[ne]=(1<<p[i-1])|(1<<p[i]);
            if(edge[ne]>>k&1)za=ne;
            if(edge[ne]>>(k+1)&1)zb=ne;
            ++ne;
        }
        assert(ne==k&&za!=zb);
        ea=kind?j:j-1;eb=k-1;
        for(int a=0;a<k;++a)for(int b=0;b<k;++b){
            bits[0]=ea;bits[1]=eb;bits[2]=a;bits[3]=b;
            bd=(1<<ea)|(1<<eb)|(1<<a)|(1<<b);
            if(pc(bd)!=4||((edge[za]|edge[zb])&bd))continue;
            to[a]=edge[za];to[b]=edge[zb];
            int free=full^(1<<za)^(1<<zb),clean=0;
            for(int l=free;l;l&=l-1)if(!(edge[low(l)]&bd))clean|=l&-l;
            entries(full^(1<<a)^(1<<b),free,clean);
        }
    }
    void run(int size,int type){
        k=size;kind=type;full=(1<<k)-1;
        // Kind 0: interchange both paths. Kind 1: target-target and entry-entry.
        for(j=1;j<=(kind?k-2:k/2);++j)paths();
        cout<<"{\"k\":"<<k<<",\"kind\":"<<kind<<",\"partial\":"<<partial
            <<",\"leaves\":"<<leaves<<",\"single\":"<<single<<",\"match\":["
            <<match[0]<<","<<match[1]<<"]}"<<endl;
    }
};
int main(int argc,char**argv){
    int a=argc>1?atoi(argv[1]):12, b=argc>2?atoi(argv[2]):13;
    assert(5<=a&&a<=b&&b<=14);
    for(int k=a;k<=b;++k)for(int t=0;t<2;++t)Search{}.run(k,t);
}
