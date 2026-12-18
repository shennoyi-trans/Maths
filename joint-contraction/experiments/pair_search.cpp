// Two-port cubic SAT transfer. Test the symmetric and alternating blocks.
#include <array>
#include <iostream>
#include <algorithm>
#include <set>
using namespace std;
using Table=array<int,16>;
int main(){
    int edges[6][2]={{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}};
    set<Table> symmetric;
    long long tested=0;
    for(int s=0;s<64;s++){
        int valid[64]={};
        for(int x=0;x<64;x++){
            int mask=0;
            for(int i=0;i<6;i++){
                if(x>>i&1) mask|=1<<edges[i][0];
                if((x^s)>>i&1) mask|=1<<edges[i][1];
            }
            valid[x]=mask==15;
        }
        for(int o:{1,5}){
            int g[4],j=0;
            for(int i=1;i<6;i++) if(i!=o)g[j++]=i;
            do {
                if(g[0]>g[1]||g[2]>g[3])continue;
                for(int d=0;d<64;d++){
                    Table T={};
                    for(int x=0;x<64;x++)if(valid[x]){
                        int r=x^d;
                        int a=(r>>g[0]|r>>g[1])&1,b=(r>>g[2]|r>>g[3])&1;
                        for(int z=0;z<4;z++) if((a||(z>>1))&&(b||(z&1)))
                            T[4*z+2*(r&1)+(r>>o&1)]++;
                    }
                    for(int f=0;f<4;f++)for(int h=0;h<4;h++){
                        Table A;
                        for(int i=0;i<16;i++)A[i]=T[i^(f*4+h)];
                        tested++;
                        if(A[1]!=A[2]||A[4]!=A[8]||A[5]!=A[10]||A[6]!=A[9]||
                           A[7]!=A[11]||A[13]!=A[14]||A[5]==A[6])continue;
                        if(!symmetric.insert(A).second)continue;
                        cout<<s<<" "<<o<<" "<<d<<" "<<f<<" "<<h<<" ";
                        for(auto i:g)cout<<i;
                        for(int i:A)cout<<" "<<i;
                        cout<<"\n";
                    }
                }
            }while(next_permutation(g,g+4));
        }
    }
    cerr<<tested<<" "<<symmetric.size()<<"\n";
}
