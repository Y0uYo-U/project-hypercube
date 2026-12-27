/* Classification tests on five variables. All objectives and transitions
   use fixed-point integers with ten fractional bits, enough for two
   independent trees of depth five. No solver or external enumeration.
   Portable C99. When NO_HEADERS is defined the bundled Lean Windows
   compiler can use the two C runtime declarations below. */
#ifdef NO_HEADERS
extern int printf(const char*,...);
extern void abort(void);
#else
#include <stdio.h>
#include <stdlib.h>
#include <limits.h>
#endif
typedef unsigned int U;
typedef unsigned short H;
typedef unsigned long long W;
static void ensure(int h) { if(!h) abort(); }

enum { T=768, N=65536, F=243, UNIT=1024 };
static H maps[T][2][256],col[T],canon[N];
static int beg[N+1];
static H ids[N*T/2+1];  /* At most 384 normalizers per 4-bit table. */
static int permutations;
/* Check every transition at run time as well as by the denominator bound. */
static inline int avg(int a,int b){
  ensure(a>=0 && b>=0 && a<=5*UNIT && b<=5*UNIT && !((a+b)&1));
  return (a+b)/2;
}
static void make_tables(int d,U used,int p[4]){
  if(d<4){
    for(int i=0;i<4;i++) if(!(used>>i&1)){
      p[d]=i; make_tables(d+1,used|(1u<<i),p);
    }
    return;
  }
  for(int a=0;a<16;a++) for(int b=0;b<2;b++){
    int t=permutations++;
    col[t]=b ? 65535 : 0;
    for(int x=0;x<16;x++){
      int y=a;
      for(int i=0;i<4;i++) if(x>>i&1) y^=1<<p[i];
      for(int w=0;w<256;w++) if(w>>(x%8)&1)
        maps[t][x/8][w]|=(H)(1u<<y);
    }
  }
}
static inline H morph(int i,H x){
  return maps[i][0][x&255] ^ maps[i][1][x>>8] ^ col[i];
}
static void canon4(void){
  int p[4]={0},n=0,reps=0;
  ensure(sizeof(U)==4 && sizeof(H)==2 && sizeof(W)>=8);
  make_tables(0,0,p); ensure(permutations==T);
  for(int a=0;a<N;a++){
    int best=N;
    for(int j=0;j<T;j++){
      int v=morph(j,(H)a);
      if(v<best) {best=v; n=beg[a];}
      if(v==best) ids[n++]=(H)j;
    }
    canon[a]=(H)best; beg[a+1]=n;
    reps+=best==a;
  }
  ensure(reps==222);
}
/* A 5-bit map chooses either side of one of the five hyperplanes,
   then identifies that face with the input 4-cube via one of 768 maps.
   A and B transform together. The canonical ordered pair minimizes
   the first word A, then the second word B. Count every stabilizer. */
static inline int ordered(H a,H b,H first,H second){
  if(canon[first]!=a) return canon[first]>a ? 0 : -1;
  int stabilizer=0;
  for(int j=beg[first];j<beg[first+1];j++){
    H v=morph(ids[j],second);
    if(v<b) return -1;
    stabilizer+=v==b;
  }
  return stabilizer;
}
static inline int nstab(H a,H b){
  U f=a|((U)b<<16);
  int n=0;
  for(int i=4;i>=0;i--){
    U g=f;
    if(i!=4){
      /* Transpose input positions i and 4. */
      const U m[4]={0xaaaa,0xcccc,0xf0f0,0xff00};
      int delta=16-(1<<i);
      U z=(f^(f>>delta))&m[i]; g=f^z^(z<<delta);
    }
    H x=(H)g,y=(H)(g>>16);
    int e=ordered(a,b,x,y); if(e<0) return 0;
    n+=e;
    e=ordered(a,b,y,x); if(e<0) return 0;
    n+=e;
  }
  ensure(n>0 && 7680%n==0);
  return n;
}
typedef struct {int a,b; U bit;} Split;
typedef struct { U mask; int size; Split kids[5];} Face;
static Face faces[F];
static unsigned char pop[32];
static void build_faces(void){
  for(int k=1;k<32;k++) pop[k]=pop[k>>1]+(k&1);
  for(int r=0;r<F;r++){
    Face *z=&faces[r];
    int bits=0, values=0, p=1;
    for(int i=0;i<5;i++,p*=3){
      int trit=r/p%3;
      if(trit==2){
        Split s={r-2*p,r-p,1u<<i};
        z->kids[z->size++]=s;
      }else{
        bits|=1<<i; values|=trit<<i;
      }
    }
    for(int x=0;x<32;x++) if((x&bits)==values) z->mask|=1u<<x;
  }
  ensure(faces[F-1].mask==~0u);
}
typedef struct {int v,opt,R,d,common,tie; U front;} Val;
static Val dp[F];
static const char *labels[]={"C","tie","batch","more"};
static W counts[4],raw[4],open[2][2];
static void price_pass(U f){
  /* First pass: exact costs. */
  for(int r=0;r<F;r++){
    Face *z=&faces[r];
    U x=z->mask&f;
    if(!x || x==z->mask){dp[r].v=0;continue;}
    int best=6*UNIT;
    for(int j=0;j<z->size;j++){
      Split *s=&z->kids[j];
      int w=UNIT+avg(dp[s->a].v,dp[s->b].v);
      if(w<best) best=w;
    }
    dp[r].v=best;
  }
  Val *top=&dp[F-1];
  int c=top->v;
  for(int r=0;r<F;r++){
    if(!dp[r].v){dp[r].opt=0;continue;}
    Face *z=&faces[r];
    int best=c;
    for(int j=0;j<z->size;j++){
      Split *s=&z->kids[j];
      int w=UNIT+avg(dp[s->a].opt,dp[s->b].opt);
      if(w<best) best=w;
    }
    dp[r].opt=best;
  }
}

static void classify(U f,int orbit){
  price_pass(f);
  Val *top=&dp[F-1];
  int c=top->v;
  int label=0;
  if(top->opt<c){
    for(int r=0;r<F;r++){
      Val *u=&dp[r];
      u->front=1u; u->d=0; u->R=u->v; u->tie=0; u->common=0;
      if(!u->v) continue;
      u->common=31;
      Face *z=&faces[r]; int first=0;
      for(int j=0;j<z->size;j++){
        Split s=z->kids[j]; Val *a=&dp[s.a], *b=&dp[s.b];
        if(UNIT+avg(a->v,b->v)!=u->v) continue;
        first|=s.bit;
        u->common&=s.bit|(a->common&b->common);
        u->front|=(a->front&b->front)<<s.bit;
        u->tie|=a->tie|b->tie;
        if(a->R>u->R)u->R=a->R;
        if(b->R>u->R)u->R=b->R;
        if(a->d>u->d)u->d=a->d;
        if(b->d>u->d)u->d=b->d;
      }
      u->tie|=(first&~u->common)!=0;
      for(int i=1;i<32;i++) if((u->front>>i&1)&&pop[i]>u->d)u->d=pop[i];
    }
    if(top->tie&&top->R>c)label=1;
    else if(top->d*UNIT>c)label=2;
    else {
      label=3;
      open[top->tie][top->R>c]++;
      printf("remaining %08x %d %d %d %d %d %d\n",f,c,top->opt,top->R,top->d,top->tie,orbit);
    }
  }
  counts[label]++; raw[label]+=orbit;
}
int main(void){
  canon4(); build_faces();
  /* The optimal abandonment value need not be a multiple of 1/32. */
  price_pass(0x97000000u);
  ensure(dp[F-1].v==35*(UNIT/16) && dp[F-1].opt==131*(UNIT/64));
  ensure(dp[F-1].opt%(UNIT/32)!=0);
  for(int a=0;a<N;a++) if(a==canon[a])
    for(int b=a;b<N;b++) if(a<=canon[b]){
      int t=nstab((H)a,(H)b);
      if(t) classify((U)a|((U)b<<16),7680/t);
    }
  W total=0,functions=0;
  for(int i=0;i<4;i++){
    total+=counts[i]; functions+=raw[i];
    printf("%s classes=%llu functions=%llu\n",labels[i],counts[i],raw[i]);
  }
  printf("remaining by tie and R>c: %llu %llu %llu %llu\n",open[0][0],open[0][1],open[1][0],open[1][1]);
  printf("total classes=%llu functions=%llu\n",total,functions);
  ensure(functions==(1ULL<<32));
  return 0;
}
