// Erdős #282 finite partial: odd-greedy lengths for 7/b.
// Dual composite-modulus tracker. See README.md for the correctness argument.
// Invariant per tracker: r = B (mod M), M | M0, where a/B is the current
// reduced remainder. Each step M shrinks by gcd(a,M)*gcd(g,M1); if the two
// trackers together cannot determine a' or g, the b is flagged for the
// independent slot tracker instead of being guessed.
#include <bits/stdc++.h>
#ifdef _OPENMP
#include <omp.h>
#endif
using namespace std;
using u64 = uint64_t; using u128 = __uint128_t;
static const int PRIMES[] = {2,3,5,7,11,13,17,19,23,29,31};
static const int NP = 11;
// Tracker A: deep in small primes. Tracker B: deep in larger primes.
static const int EXP_A[NP] = {11,8,5,4,1,1,1,1,0,0,0};
static const int EXP_B[NP] = {6,4,1,1,3,2,2,1,1,1,1};
static u64 pow_u64(u64 p,int e){u64 r=1;while(e--)r*=p;return r;}
static u64 PPOW[32][64];
static int VPTAB[512][11];
struct TablesInit{TablesInit(){
  for(int p=0;p<32;p++){PPOW[p][0]=1;for(int e=1;e<64;e++)PPOW[p][e]=PPOW[p][e-1]*(u64)p;}
  const int pr[]={2,3,5,7,11,13,17,19,23,29,31};
  for(int n=1;n<512;n++)for(int i=0;i<11;i++){int c=0,t=n;while(t%pr[i]==0){t/=pr[i];c++;}VPTAB[n][i]=c;}
}};
static TablesInit TABLES_INIT;
struct Tracker {
  u64 M0; int exp0[NP];
  u64 inv_small[512]; // inverse of x modulo M0 for x coprime to M0, else 0
  Tracker(const int* e){
    M0=1; for(int i=0;i<NP;i++){exp0[i]=e[i]; M0*=pow_u64(PRIMES[i],e[i]);}
    for(int x=1;x<512;x++){
      if(std::gcd<u64>(x,M0)!=1){inv_small[x]=0;continue;}
      // Newton iteration modulo M0 (not a power of 2): use extended Euclid.
      long long t=0,newt=1; u64 r=M0,newr=x;
      // extended gcd with __int128 coefficients
      __int128 tt=0,ntt=1; u64 rr=M0,nrr=x;
      while(nrr){u64 q=rr/nrr; __int128 tmp=tt-q*ntt; tt=ntt;ntt=tmp; u64 tmp2=rr-q*nrr; rr=nrr;nrr=tmp2;}
      __int128 inv=tt%( (__int128)M0); if(inv<0)inv+=M0;
      inv_small[x]=(u64)inv; (void)t;(void)newt;(void)r;(void)newr;
    }
  }
};
static Tracker TA(EXP_A), TB(EXP_B);
// inverse of small x modulo m, gcd(x,m)=1, via extended Euclid (__int128 coeffs)
static u64 inv_mod_small(int x,u64 m){
  if(m==1) return 0;
  __int128 t=0,nt=1; u64 r=m,nr=(u64)x;
  while(nr){u64 q=r/nr; __int128 tmp=t-(__int128)q*nt; t=nt;nt=tmp; u64 tmp2=r-q*nr; r=nr;nr=tmp2;}
  __int128 inv=t%(__int128)m; if(inv<0)inv+=m; return (u64)inv;
}
static u64 inv_small_mod(const Tracker* T,int x,u64 m){
  if(m==1) return 0;
  if(T->inv_small[x]) return T->inv_small[x]%m;
  return inv_mod_small(x,m);
}
struct State{ u64 M,r; int e[NP]; };
static int vp_small(int n,int p){
  if(n<512&&p<32){
    // index into PRIMES
    static const int idx[32]={-1,-1,0,1,-1,2,-1,3,-1,-1,-1,4,-1,5,-1,-1,-1,6,-1,7,-1,-1,-1,8,-1,-1,-1,-1,-1,9,-1,10};
    int i=idx[p]; if(i>=0)return VPTAB[n][i];
  }
  int c=0;while(n%p==0){n/=p;c++;}return c;
}
// capped valuation of a number known mod M (residue res), prime index pi,
// cap v: returns exact min(val,v+1) if determined, else -1; lb = lower bound capped at v+1.
static int capped_val(u64 res,int e,int p,int v,int&lb){
  if(e==0){lb=0;return -1;}
  int lim=min(e,v+1);
  u64 mod=(p<32?PPOW[p][lim]:pow_u64(p,lim));
  if(res%mod!=0){
    int c=0; u64 t=res; while(t%p==0){t/=p;c++;}
    lb=min(c,v+1); return lb;
  }
  if(lim==v+1){lb=v+1;return v+1;}
  lb=e; return -1;
}
struct Result{int length; int flag; int traj[256]; int tlen;};
// flag codes: 0 none, 1 ap undetermined, 2 g undetermined, 3 a too big, 4 too long, 5 internal
static Result track7(u64 b){
  Result R; R.length=-1;R.flag=0;R.tlen=0;
  State S[2];
  const Tracker* T[2]={&TA,&TB};
  for(int k=0;k<2;k++){S[k].M=T[k]->M0;S[k].r=b%S[k].M;for(int i=0;i<NP;i++)S[k].e[i]=T[k]->exp0[i];}
  int a=7; int terms=0; R.traj[R.tlen++]=a;
  while(true){
    if(a==1){R.length=terms+1;return R;}
    if(a>200){R.flag=3;return R;}
    int ap=-1;
    for(int k=0;k<2;k++) if(S[k].M%(2*a)==0){ap=(int)((a-(long long)(S[k].r%(2*a)))%(2*a)); if(ap<0)ap+=2*a; break;}
    if(ap<0){R.flag=1;return R;}
    terms++;
    if(ap==0){R.length=terms;return R;}
    // u residues per tracker modulo M1
    u64 M1[2],u[2]; int e1[2][NP];
    for(int k=0;k<2;k++){
      u64 d=std::gcd<u64>(a,S[k].M%a); M1[k]=S[k].M/d;
      u64 rhs=((S[k].r+ap)/d)%M1[k];
      int ad=a/(int)d;
      u64 inv=inv_small_mod(T[k],ad,M1[k]);
      u[k]=(u64)((u128)rhs*inv%M1[k]);
      for(int i=0;i<NP;i++) e1[k][i]=S[k].e[i]-min(S[k].e[i],vp_small(a,PRIMES[i]));
    }
    // g = gcd(ap, B*u), prime by prime
    int g=1; int tmp=ap;
    for(int p=2;p*p<=tmp;p+=(p==2?1:2)){
      if(tmp%p)continue; int v=0; while(tmp%p==0){tmp/=p;v++;}
      if(p==2) continue; // B,u odd
      int pi=-1; for(int i=0;i<NP;i++) if(PRIMES[i]==p)pi=i;
      int bestB=-1,bestU=-1,lbB=0,lbU=0;
      if(pi>=0){
        for(int k=0;k<2;k++){
          int lb; int cv=capped_val(S[k].r,S[k].e[pi],p,v,lb); lbB=max(lbB,lb); if(cv>=0)bestB=cv;
          cv=capped_val(u[k],e1[k][pi],p,v,lb); lbU=max(lbU,lb); if(cv>=0)bestU=cv;
        }
      }
      int expg;
      if(lbB+lbU>=v) expg=v;
      else if(bestB>=0&&bestU>=0) expg=min(v,bestB+bestU);
      else {R.flag=2;return R;}
      g*=pow_u64(p,expg);
    }
    if(tmp>1){ // prime factor > sqrt, could be >31
      int p=tmp,v=1; int pi=-1; for(int i=0;i<NP;i++) if(PRIMES[i]==p)pi=i;
      int bestB=-1,bestU=-1,lbB=0,lbU=0;
      if(pi>=0) for(int k=0;k<2;k++){
        int lb; int cv=capped_val(S[k].r,S[k].e[pi],p,v,lb); lbB=max(lbB,lb); if(cv>=0)bestB=cv;
        cv=capped_val(u[k],e1[k][pi],p,v,lb); lbU=max(lbU,lb); if(cv>=0)bestU=cv;
      }
      int expg;
      if(lbB+lbU>=v) expg=v;
      else if(bestB>=0&&bestU>=0) expg=min(v,bestB+bestU);
      else {R.flag=2;return R;}
      g*=pow_u64(p,expg);
    }
    int a_next=ap/g;
    // update trackers: B' = B*u/g modulo M2=M1/gcd(g,M1)
    for(int k=0;k<2;k++){
      u64 d2=std::gcd<u64>(g,M1[k]%g); u64 M2=M1[k]/d2;
      u128 prod=(u128)(S[k].r%M1[k])*u[k];
      if(prod%d2!=0){R.flag=5;return R;}
      u64 rhs=(u64)((prod/d2)%M2);
      int gd=g/(int)d2;
      u64 inv=inv_small_mod(T[k],gd,M2);
      S[k].r=(u64)((u128)rhs*inv%M2);
      S[k].M=M2;
      for(int i=0;i<NP;i++) S[k].e[i]=e1[k][i]-min(e1[k][i],vp_small(g,PRIMES[i]));
    }
    a=a_next; if(R.tlen<256)R.traj[R.tlen++]=a;
    if(terms>200){R.flag=4;return R;}
  }
}

// ---- Independent prime-power slot tracker (fallback + verification) ----
// State per prime p<=61: r = B mod p^e, e starts maximal with p^e<2^63 and
// decreases by v_p(a)+v_p(g) each step. See README for derivation.
static const int SLOT_PRIMES[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407,3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201,4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463,4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733,4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303,5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569,5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843,5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131,6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373,6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691,6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967,6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247,7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559,7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841,7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431,8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719,8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007,9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293,9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551,9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851,9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159,10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457,10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753,10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083,11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393,11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719,11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007,12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301,12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583,12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899,12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171,13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487,13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649,13669,13679,13681,13687,13691,13693,13697,13709,13711,13721,13723,13729,13751,13757,13759,13763,13781,13789,13799,13807,13829,13831,13841,13859,13873,13877,13879,13883,13901,13903,13907,13913,13921,13931,13933,13963,13967,13997,13999,14009,14011,14029,14033,14051,14057,14071,14081,14083,14087,14107,14143,14149,14153,14159,14173,14177,14197,14207,14221,14243,14249,14251,14281,14293,14303,14321,14323,14327,14341,14347,14369,14387,14389,14401,14407,14411,14419,14423,14431,14437,14447,14449,14461,14479,14489,14503,14519,14533,14537,14543,14549,14551,14557,14561,14563,14591,14593,14621,14627,14629,14633,14639,14653,14657,14669,14683,14699,14713,14717,14723,14731,14737,14741,14747,14753,14759,14767,14771,14779,14783,14797,14813,14821,14827,14831,14843,14851,14867,14869,14879,14887,14891,14897,14923,14929,14939,14947,14951,14957,14969,14983,15013,15017,15031,15053,15061,15073,15077,15083,15091,15101,15107,15121,15131,15137,15139,15149,15161,15173,15187,15193,15199,15217,15227,15233,15241,15259,15263,15269,15271,15277,15287,15289,15299,15307,15313,15319,15329,15331,15349,15359,15361,15373,15377,15383,15391,15401,15413,15427,15439,15443,15451,15461,15467,15473,15493,15497,15511,15527,15541,15551,15559,15569,15581,15583,15601,15607,15619,15629,15641,15643,15647,15649,15661,15667,15671,15679,15683,15727,15731,15733,15737,15739,15749,15761,15767,15773,15787,15791,15797,15803,15809,15817,15823,15859,15877,15881,15887,15889,15901,15907,15913,15919,15923,15937,15959,15971,15973,15991,16001,16007,16033,16057,16061,16063,16067,16069,16073,16087,16091,16097,16103,16111,16127,16139,16141,16183,16187,16189,16193,16217,16223,16229,16231,16249,16253,16267,16273,16301,16319,16333,16339,16349,16361,16363,16369,16381,16411,16417,16421,16427,16433,16447,16451,16453,16477,16481,16487,16493,16519,16529,16547,16553,16561,16567,16573,16603,16607,16619,16631,16633,16649,16651,16657,16661,16673,16691,16693,16699,16703,16729,16741,16747,16759,16763,16787,16811,16823,16829,16831,16843,16871,16879,16883,16889,16901,16903,16921,16927,16931,16937,16943,16963,16979,16981,16987,16993,17011,17021,17027,17029,17033,17041,17047,17053,17077,17093,17099,17107,17117,17123,17137,17159,17167,17183,17189,17191,17203,17207,17209,17231,17239,17257,17291,17293,17299,17317,17321,17327,17333,17341,17351,17359,17377,17383,17387,17389,17393,17401,17417,17419,17431,17443,17449,17467,17471,17477,17483,17489,17491,17497,17509,17519,17539,17551,17569,17573,17579,17581,17597,17599,17609,17623,17627,17657,17659,17669,17681,17683,17707,17713,17729,17737,17747,17749,17761,17783,17789,17791,17807,17827,17837,17839,17851,17863,17881,17891,17903,17909,17911,17921,17923,17929,17939,17957,17959,17971,17977,17981,17987,17989,18013,18041,18043,18047,18049,18059,18061,18077,18089,18097,18119,18121,18127,18131,18133,18143,18149,18169,18181,18191,18199,18211,18217,18223,18229,18233,18251,18253,18257,18269,18287,18289,18301,18307,18311,18313,18329,18341,18353,18367,18371,18379,18397,18401,18413,18427,18433,18439,18443,18451,18457,18461,18481,18493,18503,18517,18521,18523,18539,18541,18553,18583,18587,18593,18617,18637,18661,18671,18679,18691,18701,18713,18719,18731,18743,18749,18757,18773,18787,18793,18797,18803,18839,18859,18869,18899,18911,18913,18917,18919,18947,18959,18973,18979,19001,19009,19013,19031,19037,19051,19069,19073,19079,19081,19087,19121,19139,19141,19157,19163,19181,19183,19207,19211,19213,19219,19231,19237,19249,19259,19267,19273,19289,19301,19309,19319,19333,19373,19379,19381,19387,19391,19403,19417,19421,19423,19427,19429,19433,19441,19447,19457,19463,19469,19471,19477,19483,19489,19501,19507,19531,19541,19543,19553,19559,19571,19577,19583,19597,19603,19609,19661,19681,19687,19697,19699,19709,19717,19727,19739,19751,19753,19759,19763,19777,19793,19801,19813,19819,19841,19843,19853,19861,19867,19889,19891,19913,19919,19927,19937,19949,19961,19963,19973,19979,19991,19993,19997,20011};
static const int NSLOT=2263;
static const int SLOT_CORE=18;
static const int SLOT_EXT=78;
struct SlotTable{
  int E[NSLOT]; u64 modE[NSLOT]; u64 pw[NSLOT][64]; u64 inv[NSLOT][2048];
  SlotTable(){
    for(int i=0;i<NSLOT;i++){int p=SLOT_PRIMES[i];int e=0;u64 m=1;
      while(m<= (u64)4e18/(u64)p){m*=p;e++;}
      E[i]=e;modE[i]=m;pw[i][0]=1;for(int j=1;j<64;j++)pw[i][j]=pw[i][j-1]*(u64)p;
      for(int x=1;x<2048;x++) inv[i][x]=(i<78&&x%p!=0)?inv_mod_small(x,m):0;
    }
  }
};
static SlotTable ST;
static u64 slot_inv(int i,int x,u64 mod){
  if(mod==1)return 0;
  if(x<2048&&ST.inv[i][x])return ST.inv[i][x]%mod;
  return inv_mod_small(x,mod);
}
static int slot_index(int p,int nslot){for(int i=0;i<nslot;i++)if(SLOT_PRIMES[i]==p)return i;return -1;}
static Result track7_slot(u64 b,int nslot=NSLOT){
  Result R;R.length=-1;R.flag=0;R.tlen=0;
  u64 r[NSLOT];int e[NSLOT];
  for(int i=0;i<nslot;i++){e[i]=ST.E[i];r[i]=b%ST.modE[i];}
  int a=7,terms=0;R.traj[R.tlen++]=a;
  while(true){
    if(a==1){R.length=terms+1;return R;}
    if(a>10000){R.flag=3;return R;}
    // B mod 2a via CRT over prime powers dividing 2a
    int mod2a=2*a; int rem=0,cur=1; int tmp=mod2a; bool ok=true;
    for(int p=2;p*p<=tmp;p+=(p==2?1:2)) if(tmp%p==0){
      int v=0;while(tmp%p==0){tmp/=p;v++;}
      int i=slot_index(p,nslot); if(i<0||e[i]<v){ok=false;break;}
      int q=(int)ST.pw[i][v]; int res=(int)(r[i]%q);
      // solve rem + cur*t = res (mod q)
      int inv=0; for(int t=1;t<q;t++) if((cur*t)%q==1){inv=t;break;}
      int t=((res-rem)%q+q)%q*inv%q; rem+=cur*t; cur*=q;
    }
    if(ok&&tmp>1){
      int p=tmp;int i=slot_index(p,nslot); if(i<0||e[i]<1)ok=false;
      else{int q=p;int res=(int)(r[i]%q);int inv=0;for(int t=1;t<q;t++)if((cur*t)%q==1){inv=t;break;}
        int t=((res-rem)%q+q)%q*inv%q;rem+=cur*t;cur*=q;}
    }
    if(!ok){R.flag=1;return R;}
    int ap=(a-rem)%mod2a; if(ap<0)ap+=mod2a;
    terms++;
    if(ap==0){R.length=terms;return R;}
    // g prime by prime
    int g=1; tmp=ap;
    for(int p=2;p*p<=tmp;p+=(p==2?1:2)) if(tmp%p==0){
      int v=0;while(tmp%p==0){tmp/=p;v++;}
      if(p==2)continue;
      int i=slot_index(p,nslot); if(i<0){R.flag=2;return R;}
      int lb; int vB=capped_val(r[i],e[i],p,v,lb); int lbB=lb;
      int va=vp_small(a,p);
      if(e[i]<va){R.flag=2;return R;}
      int eu=e[i]-va;
      u64 mod_e=ST.pw[i][e[i]];
      u64 Rr=(r[i]+ap)%mod_e;
      u64 u_res=0;
      if(eu>0){
        u64 mod_eu=ST.pw[i][eu];
        int a0=a/(int)ST.pw[i][va];
        u_res=(u64)((u128)((Rr/ST.pw[i][va])%mod_eu)*(slot_inv(i,a0,mod_eu))%mod_eu);
      }
      int vU=capped_val(u_res,eu,p,v,lb); int lbU=lb;
      int expg;
      if(lbB+lbU>=v)expg=v;
      else if(vB>=0&&vU>=0)expg=min(v,vB+vU);
      else{R.flag=2;return R;}
      g*=(int)pow_u64(p,expg);
    }
    if(tmp>1){
      int p=tmp,v=1;int i=slot_index(p,nslot); if(i<0){R.flag=2;return R;}
      int lb;int vB=capped_val(r[i],e[i],p,v,lb);int lbB=lb;
      int va=vp_small(a,p); if(e[i]<va){R.flag=2;return R;}
      int eu=e[i]-va;u64 mod_e=ST.pw[i][e[i]];u64 Rr=(r[i]+ap)%mod_e;u64 u_res=0;
      if(eu>0){u64 mod_eu=ST.pw[i][eu];int a0=a/(int)ST.pw[i][va];
        u_res=(u64)((u128)((Rr/ST.pw[i][va])%mod_eu)*(slot_inv(i,a0,mod_eu))%mod_eu);}
      int vU=capped_val(u_res,eu,p,v,lb);int lbU=lb;int expg;
      if(lbB+lbU>=v)expg=v;else if(vB>=0&&vU>=0)expg=min(v,vB+vU);else{R.flag=2;return R;}
      g*=p;
      if(expg==0)g/=p;
    }
    int a_next=ap/g;
    // update slots
    for(int i=0;i<nslot;i++){
      int p=SLOT_PRIMES[i];int va=vp_small(a,p);int vg=vp_small(g,p);
      int enew=e[i]-va-vg;
      if(enew<0){R.flag=6;return R;}
      u64 mod_e=ST.pw[i][e[i]];
      u64 Rr=(r[i]+ap)%mod_e;
      int eug=enew+vg;
      u64 mod_eug=ST.pw[i][eug];
      int a0=a/(int)ST.pw[i][va];
      u64 u_res=(u64)((u128)((Rr/ST.pw[i][va])%mod_eug)*(slot_inv(i,a0,mod_eug))%mod_eug);
      u64 prod=(u64)((u128)(r[i]%mod_eug)*u_res%mod_eug);
      if(prod%ST.pw[i][vg]!=0){R.flag=5;return R;}
      u64 mod_en=ST.pw[i][enew];
      int g0=g/(int)ST.pw[i][vg];
      r[i]=(u64)((u128)((prod/ST.pw[i][vg])%mod_en)*(slot_inv(i,g0,mod_en))%mod_en);
      e[i]=enew;
    }
    a=a_next;if(R.tlen<256)R.traj[R.tlen++]=a;
    if(terms>200){R.flag=4;return R;}
  }
}

struct ChunkRes{
  long long hist[512]={0}; long long valid=0,dual_flagged=0,fallback_resolved=0,unresolved=0;
  long long flagcode[8]={0};
  int best=0; u64 bestb=0;
  map<int,u64> firsts;
  vector<pair<u64,int>> cand;
  vector<u64> unresolved_list;
  unsigned long long fnv=1469598103934665603ULL;
};
static void fnv_mix(ChunkRes&C,u64 b,int len){
  unsigned long long h=C.fnv;
  for(int i=0;i<8;i++){h^=(b>>(8*i))&255;h*=1099511628211ULL;}
  h^=(unsigned)len;h*=1099511628211ULL;C.fnv=h;
}
static ChunkRes scan_range(u64 LO,u64 HI,bool slot_only){
  ChunkRes C;
  for(u64 b=LO;b<=HI;b++){
    if(b<11||(b&1)==0||b%7==0) continue;
    C.valid++;
    Result R=slot_only?track7_slot(b,SLOT_CORE):track7(b);
    if(R.flag){
      C.dual_flagged++;C.flagcode[R.flag]++;
      R=track7_slot(b,SLOT_EXT);
      if(R.flag)R=track7_slot(b);
      if(!R.flag)C.fallback_resolved++;
    }
    if(R.flag){C.unresolved++;C.unresolved_list.push_back(b);continue;}
    C.hist[R.length]++;
    fnv_mix(C,b,R.length);
    if(R.length>C.best){C.best=R.length;C.bestb=b;}
    if(!C.firsts.count(R.length))C.firsts[R.length]=b;
    if(R.length>=15)C.cand.push_back({b,R.length});
  }
  return C;
}
int main(int argc,char**argv){
  // usage: scan282 LO HI OUTFILE        dual tracker + slot fallback
  //        scan282 --slot-scan LO HI OUTFILE   slot tracker only (2nd impl)
  //        scan282 --one B | --slot-one B
  if(argc>=3 && string(argv[1])=="--slot-one"){
    u64 b=strtoull(argv[2],0,10); Result R=track7_slot(b);
    cout<<"b="<<b<<" length="<<R.length<<" flag="<<R.flag<<" traj=";
    for(int i=0;i<R.tlen;i++)cout<<(i?",":"")<<R.traj[i];
    cout<<"\n"; return 0;
  }
  if(argc>=3 && string(argv[1])=="--one"){
    u64 b=strtoull(argv[2],0,10); Result R=track7(b);
    cout<<"b="<<b<<" length="<<R.length<<" flag="<<R.flag<<" traj=";
    for(int i=0;i<R.tlen;i++)cout<<(i?",":"")<<R.traj[i];
    cout<<"\n"; return 0;
  }
  if(argc>=4 && string(argv[1])=="--dump"){
    u64 LO=strtoull(argv[2],0,10), HI=strtoull(argv[3],0,10);
    for(u64 b=LO;b<=HI;b++){
      if(b<11||(b&1)==0||b%7==0) continue;
      Result R=track7(b);
      if(R.flag){R=track7_slot(b,SLOT_EXT); if(R.flag)R=track7_slot(b);}
      cout<<b<<" "<<R.length<<" "<<R.flag;
      for(int i=0;i<R.tlen;i++)cout<<" "<<R.traj[i];
      cout<<"\n";
    }
    return 0;
  }
  bool slot_only=false; int off=0;
  if(argc>=5 && string(argv[1])=="--slot-scan"){slot_only=true;off=1;}
  u64 LO=strtoull(argv[1+off],0,10), HI=strtoull(argv[2+off],0,10);
  string out=argv[3+off];
  int T=4;
  vector<ChunkRes> parts(T);
  #pragma omp parallel num_threads(4)
  {
    int tid=0;
    #ifdef _OPENMP
    tid=omp_get_thread_num();
    #endif
    u64 span=(HI-LO+1+T-1)/T;
    u64 lo=LO+span*tid, hi=min(HI,lo+span-1);
    if(lo<=HI) parts[tid]=scan_range(lo,hi,slot_only);
  }
  ChunkRes C;
  for(int t=0;t<T;t++){
    auto&P=parts[t];
    C.valid+=P.valid;C.dual_flagged+=P.dual_flagged;
    C.fallback_resolved+=P.fallback_resolved;C.unresolved+=P.unresolved;
    for(int i=0;i<512;i++)C.hist[i]+=P.hist[i];
    for(int i=0;i<8;i++)C.flagcode[i]+=P.flagcode[i];
    if(P.best>C.best){C.best=P.best;C.bestb=P.bestb;}
    for(auto&kv:P.firsts) if(!C.firsts.count(kv.first))C.firsts[kv.first]=kv.second;
    C.cand.insert(C.cand.end(),P.cand.begin(),P.cand.end());
    C.unresolved_list.insert(C.unresolved_list.end(),P.unresolved_list.begin(),P.unresolved_list.end());
  }
  ofstream f(out);
  f<<"lo "<<LO<<"\nhi "<<HI<<"\nmode "<<(slot_only?"slot":"dual+slot-fallback")<<"\n";
  f<<"valid "<<C.valid<<"\ndual_flagged "<<C.dual_flagged
   <<"\nfallback_resolved "<<C.fallback_resolved
   <<"\nunresolved "<<C.unresolved<<"\n";
  f<<"flagcodes"; for(int i=1;i<8;i++)f<<" "<<i<<":"<<C.flagcode[i]; f<<"\n";
  f<<"best "<<C.best<<" bestb "<<C.bestb<<"\n";
  f<<"hist"; for(int i=0;i<512;i++) if(C.hist[i]) f<<" "<<i<<":"<<C.hist[i]; f<<"\n";
  f<<"firsts"; for(auto&kv:C.firsts) f<<" "<<kv.first<<":"<<kv.second; f<<"\n";
  f<<"cand"; for(auto&pr:C.cand) f<<" "<<pr.first<<":"<<pr.second; f<<"\n";
  f<<"unresolved_list"; for(u64 b:C.unresolved_list) f<<" "<<b; f<<"\n";
  cout<<out<<" valid="<<C.valid<<" dual_flagged="<<C.dual_flagged
      <<" fallback_resolved="<<C.fallback_resolved<<" unresolved="<<C.unresolved
      <<" best="<<C.best<<"@"<<C.bestb<<"\n";
  return C.unresolved?2:0;
}
