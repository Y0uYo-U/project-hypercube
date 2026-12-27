/* Full bit-query DP for the 73-bit tester. The three pools have
   t=3 parities of length L=8. Within each pool, uncompleted parities
   are interchangeable and remember only the number of unread bits.
   A parity pulse at its last bit is fair, even after any interleaving.
   All costs below count actual raw bits. Scale 2^10 is sufficient
   since only nine pulses and the selector are random transitions. */
#ifdef NO_HEADERS
extern int printf(const char*,...);
extern void abort(void);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
enum { L=8, N=166, UNIT=1024 };
static int nd[9][9][9], ready[N], count[N],child[N][3];
static int memo[3][N][N][N];
static int possible(int i,int v){
  if(!i) return v;
  if(i==1) return !v;
  return 1;
}
static void make(void){
  int top=1;
  for(int k=0;k<=L;k++)for(int j=0;j<=k;j++)for(int i=0;i<=j;i++){
    int h=top++;
    nd[i][j][k]=h;
    if(i)child[h][count[h]++]=nd[i-1][j][k];
    if(j>i)child[h][count[h]++]=nd[i][j-1][k];
    if(k>j)child[h][count[h]++]=nd[i][j][k-1];
    ready[h]=i==1 || (!i&&(j==1 || (!j&&k==1)));
  }
  if(top!=N)abort();
}
static int flags[3][3][3][3];
static int mode(int a){return a>=2?2:a;}
int main(void){
  make();
  for(int x=0;x<3;x++)for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int z=0;z<3;z++){
    int got=0;
    for(int p=0;p<2;p++) if(x==2||x==p)
    for(int i=0;i<2;i++) if(possible(a,i))
    for(int j=0;j<2;j++) if(possible(b,j))
    for(int k=0;k<2;k++) if(possible(z,k)){
      int outcome=(i&&j)||(k&&(p?j:i));
      got|=1<<outcome;
    }
    flags[x][a][b][z]=(got==3);
  }
  long long starts=0;
  for(int x=0;x<3;x++)for(int i=0;i<N;i++)for(int j=0;j<N;j++)for(int k=0;k<N;k++){
    if(!flags[x][mode(i)][mode(j)][mode(k)])continue;
    starts++;
    int v=(x==2)?(memo[0][i][j][k]+memo[1][i][j][k])/2:100*UNIT;
    for(int r=0;r<count[i];r++){
      int a=memo[x][child[i][r]][j][k];
      int w=(r==0 && ready[i])?(a+memo[x][0][j][k])/2:a;
      if(w<v)v=w;
    }
    for(int r=0;r<count[j];r++){
      int b=memo[x][i][child[j][r]][k];
      int w=(r==0 && ready[j])?(b+memo[x][i][0][k])/2:b;
      if(w<v)v=w;
    }
    for(int r=0;r<count[k];r++){
      int z=memo[x][i][j][child[k][r]];
      int w=(r==0 && ready[k])?(z+memo[x][i][j][0])/2:z;
      if(w<v)v=w;
    }
    memo[x][i][j][k]=v+UNIT;
  }
  int a=memo[0][N-1][N-1][N-1],b=memo[1][N-1][N-1][N-1],c=memo[2][N-1][N-1][N-1];
  if(a!=b||b+UNIT!=c||a!=14*UNIT+7*2*8*63*UNIT/(8*64))abort();
  printf("PASS t=3 L=8 actual bit probes, %d states, %lld nonterminal\n",3*N*N*N,starts);
  printf("Known selector %d/%d. Unseen selector %d/%d.\n",a,UNIT,c,UNIT);
  return 0;
}
