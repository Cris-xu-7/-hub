/* Gomoku 9 - 15x15 freestyle. Judge entry: choose_move(board,player).
 * Compile with -DLOCAL_TEST for the optional text protocol.
 * Internally a square is 15*row+col and colours are indexed from zero.
 */
#ifndef _POSIX_C_SOURCE
#define _POSIX_C_SOURCE 200809L
#endif
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <ctype.h>
#ifdef _WIN32
#include <windows.h>
#endif
#if defined(__has_include)
# if __has_include("gomoku.h")
#  include "gomoku.h"
#  define HAVE_GOMOKU_H
# endif
#endif
#ifndef HAVE_GOMOKU_H
enum { BOARD_SIZE=15, EMPTY=0, BLACK=1, WHITE=2 };
typedef struct { int row,col; } Move;
#endif

#ifndef MOVE_MS
#define MOVE_MS 650
#endif
#define N 15
#define NN 225
#define MID 112
#define MAXPLY 100
#define WIN 30000
#define INF 32000
typedef char size_check[(BOARD_SIZE==15)?1:-1];
typedef uint64_t U64;
typedef uint8_t U8;
typedef uint16_t U16;
typedef struct { U64 b[4]; } Set;
#define BIT(q) (UINT64_C(1)<<((q)&63))
#define HAS(s,q) ((s).b[(q)>>6]&BIT(q))
#define MARK(s,q) ((s).b[(q)>>6]|=BIT(q))
#define ANY(s) ((s).b[0]|(s).b[1]|(s).b[2]|(s).b[3])
static inline int lowbit(U64 b) {
#if defined(__GNUC__) || defined(__clang__)
    return __builtin_ctzll(b);
#else
    int i=0;
    while(!(b&1)) { i++; b>>=1; }
    return i;
#endif
}
#define EACH(s,i,mask,q) for(int i=0;i<4;i++) \
    for(U64 mask=(s).b[i];mask && ((q)=64*i+lowbit(mask),1);mask&=mask-1)

static double now_ms(void) {
#ifdef _WIN32
    LARGE_INTEGER x;
    static double rate;
    if(!rate) { QueryPerformanceFrequency(&x); rate=1000./x.QuadPart; }
    QueryPerformanceCounter(&x);
    return x.QuadPart*rate;
#else
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC,&ts);
    return 1000.*ts.tv_sec+1e-6*ts.tv_nsec;
#endif
}
static double deadline;
static int nodes,stop;
static inline int expired(void) {
    if((++nodes&511)==0 && now_ms()>=deadline) stop=1;
    return stop;
}

/* A line is the eight intersections around the proposed move. Each
 * takes two bits (0 empty, 1/2 stone, 3 wall). A four is open iff it
 * has two distinct winning continuations, including broken shapes.
 * Separate straight threes and flexible twos from single-gap ones. */
enum { ZERO, B2, F2, S2, B3, F3, S3, B4, F4, FIVE };
enum { NONE, TWO, PAIR, TWOS, SLEEP, PLUS, THREE, COMBO, FORK,
       FOUR, FOURPLUS, FOURTHREE, OPEN, MATE };

typedef struct { short val; U8 cat, bonus; } Pattern;
static Pattern point[10000];
static unsigned lines[65536];
static U8 blockers[2][65536];
static const int power[4]={1,10,100,1000};
static const int axis[4]={1,15,16,14};
static const int dx[4]={1,0,1,-1}, dy[4]={0,1,1,1};

static void build_lines(void) {
    static U8 cls[65536];
    for(int side=0;side<2;side++) {
        int stone=side+1;
        /* Filling an empty slot increases the key, so all children
         * are already classified when this key is visited. */
        for(int k=65535;k>=0;k--) {
            int run=1, wins=0,four=0,three=0,two=0,closed=0;
            for(int i=3;i>=0 && ((k>>(2*i))&3)==stone;i--) run++;
            for(int i=4;i<8 && ((k>>(2*i))&3)==stone;i++) run++;
            if(run>=5) cls[k]=FIVE;
            else {
                for(int i=0;i<16;i+=2) if(!((k>>i)&3)) {
                    int v=cls[k|(stone<<i)];
                    wins+=v==FIVE;
                    four+=v==F4;
                    three+=v==B4;
                    two+=v==F3 || v==S3;
                    closed+=v==B3;
                }
                cls[k]= wins>=2 ? F4 : wins ? B4 : four>=2 ? S3 :
                    four ? F3 : three ? B3 : two>=3 ? S2 :
                    two ? F2 : closed ? B2 : ZERO;
            }
            lines[k]|=(unsigned)cls[k]<<(16*side);
            if(cls[k]==F4 || cls[k]==B4) {
                for(int i=0;i<8;i++) if(!((k>>(2*i))&3) &&
                    cls[k|((3-stone)<<(2*i))]<cls[k])
                    blockers[side][k]|=(U8)(1<<i);
            }
        }
    }
}

static void build_points(void) {
    static const int scores[]={0,1,5,10,11,52,84,95,1000,2000};
    for(int k=0;k<10000;k++) {
        int t=k,v=0,n[10]={0},c;
        for(int i=0;i<4;i++,t/=10) {
            n[t%10]++;
            v+=scores[t%10];
        }
        int a=n[F3]+n[S3], b=n[F2]+n[S2], d=n[B3];
        if(n[FIVE]) c=MATE;
        else if(n[F4] || n[B4]>=2) c=OPEN;
        else if(n[B4]) c=a ? FOURTHREE : (b+d ? FOURPLUS : FOUR);
        else if(a>=2) c=FORK;
        else if(a) c=b+d ? COMBO : THREE;
        else if(d) c=d+b>=2 ? PLUS : SLEEP;
        else if(b) c=b>=2 ? TWOS : PAIR;
        else c=n[B2] ? TWO : NONE;
        point[k].cat=(U8)c;
        point[k].bonus=(U8)(v<200?v:200);
        if(c==TWOS) v+=12;
        if(c==PLUS) v+=18;
        if(c==COMBO) v+=65;
        if(c==FORK) v+=360;
        if(c==FOURPLUS) v+=55;
        if(c==FOURTHREE) v+=620;
        if(c==OPEN) v=1500;
        point[k].val=(short)v;
    }
}

typedef struct {
    U16 key[4];
    unsigned id;       /* two base-10 four-direction indices */
    U8 cat[2],bonus[2];
} Cell;
typedef struct { U16 bit; U8 q,dir; } Link;
typedef struct {
    Set active,three[2],four[2],open[2];
    int win[2],finish[2],eval[2];
    U64 hash;
} State;
typedef struct { Cell before; int q; } Change;

static Cell cell[NN],blank[NN];
static U8 board[NN],central[NN],nlinks[NN];
static Link links[NN][32];
static Set near2[NN];
static U64 salt[2][NN],turn[2];
static State states[NN+2], *st;
static Change changes[NN+1][32];
static int nchanges[NN+1];
static unsigned ready;

static U64 random_key(void) {
    static U64 x=UINT64_C(0x318ec597b75921bd);
    x^=x<<13; x^=x>>7; x^=x<<17;
    return x;
}
static void init(void) {
    if(ready) return;
    build_lines();
    build_points();
    for(int q=0;q<NN;q++) {
        int x=q%N,y=q/N;
        central[q]=(U8)(14-abs(x-7)-abs(y-7));
        salt[0][q]=random_key(); salt[1][q]=random_key();
        for(int d=0;d<4;d++) for(int i=0;i<8;i++) {
            int t=i<4 ? i-4:i-3, u=x+t*dx[d],v=y+t*dy[d];
            if((unsigned)u>=N || (unsigned)v>=N) {
                blank[q].key[d]|=(U16)(3<<(2*i));
            } else {
                Link *r=&links[q][nlinks[q]++];
                r->dir=(U8)d; r->q=(U8)(v*N+u);
                r->bit=(U16)(1<<(2*(7-i)));
            }
        }
        for(int p=0;p<NN;p++)
            if(p!=q && abs(p%N-x)<=2 && abs(p/N-y)<=2) MARK(near2[q],p);
    }
    turn[0]=random_key(); turn[1]=random_key();
    ready=1;
}

/* Keep separate lists of attacks so forced nodes never scan the board.
 * MATE uses a count plus XOR: only the unique forced block is read. */
static inline void toggle(State *s,int side,int q,int c,int delta) {
    if(c==MATE) {
        s->win[side]+=delta;
        s->finish[side]^=q;
    } else if(c==OPEN) s->open[side].b[q>>6]^=BIT(q);
    else if(c>=FOUR) s->four[side].b[q>>6]^=BIT(q);
    else if(c>=THREE) s->three[side].b[q>>6]^=BIT(q);
}
static inline void change_point(State *s,Cell *a,int p,int side,int old,int id) {
    Pattern v=point[id];
    int c=a->cat[side];
    s->eval[side]+=v.val-point[old].val;
    if(c!=v.cat) {
        if(c>=THREE) toggle(s,side,p,c,-1);
        if(v.cat>=THREE) toggle(s,side,p,v.cat,1);
        a->cat[side]=v.cat;
    }
    a->bonus[side]=v.bonus;
}

/* Only empty neighbours need updates. Undo restores the previous
 * aggregate state by pointer and replays a small list of saved cells. */
static void play(int q,int side) {
    State *s=st+1;
    *s=*st;
    st=s;
    int h=(int)(s-states),cnt=0;
    board[q]=(U8)(side+1);
    s->hash^=salt[side][q];
    for(int i=0;i<2;i++) {
        int c=cell[q].cat[i];
        if(c>=THREE) toggle(s,i,q,c,-1);
        s->eval[i]-=point[(cell[q].id>>(16*i))&65535].val;
    }
    for(int i=0;i<4;i++) s->active.b[i]|=near2[q].b[i];
    for(int i=0;i<nlinks[q];i++) {
        Link r=links[q][i];
        int p=r.q,d=r.dir;
        if(board[p]) continue;
        Cell *a=&cell[p];
        changes[h][cnt].q=p;
        changes[h][cnt++].before=*a;
        int k=a->key[d], key=k|(r.bit<<side);
        a->key[d]=(U16)key;
        unsigned diff=lines[key]-lines[k];
        if(!diff) continue;
        unsigned old=a->id, id=old+power[d]*diff;
        a->id=id;
        if((old^id)&65535) change_point(s,a,p,0,old&65535,id&65535);
        if((old^id)>>16) change_point(s,a,p,1,old>>16,id>>16);
    }
    nchanges[h]=cnt;
}
static void undo(int q) {
    int h=(int)(st-states);
    Change *r=changes[h];
    for(int i=0;i<nchanges[h];i++) cell[r[i].q]=r[i].before;
    board[q]=0;
    st--;
}
static int load(const int b[N][N]) {
    st=states;
    memset(st,0,sizeof(*st));
    memset(board,0,sizeof(board));
    memcpy(cell,blank,sizeof(cell));
    for(int q=0;q<NN;q++) {
        int c=b[q/N][q%N];
        if(c==BLACK || c==WHITE) play(q,c==WHITE);
    }
    return (int)(st-states);
}
static int finish(int side) {
    if(st->win[side]==1) return st->finish[side];
    for(int q=0;q<NN;q++) if(!board[q] && cell[q].cat[side]==MATE) return q;
    return -1;
}
static int first(Set s) {
    int q;
    EACH(s,i,b,q) return q;
    return -1;
}

/* Intersect the replies to all opposing open/double fours. A reply
 * outside this set must force an immediate five to gain a tempo. */
static Set blocks(int side) {
    Set result={{0}};
    int p,num=0;
    EACH(st->open[side],i,b,p) {
        Set one={{0}};
        MARK(one,p);
        Cell *a=&cell[p];
        for(int d=0;d<4;d++) {
            int k=a->key[d],mask=blockers[side][k];
            for(;mask;mask&=mask-1) {
                int j=lowbit(mask);
                int q=p+axis[d]*(j<4?j-4:j-3);
                MARK(one,q);
            }
        }
        if(!num++) result=one;
        else for(int j=0;j<4;j++) result.b[j]&=one.b[j];
        if(!ANY(result)) break;
    }
    return result;
}



/* Attack ordering differs from the full search. An isolated closed
 * four often wastes a useful threat in a quiet position. */
typedef struct { int q,score; } Candidate;
static inline void insert(Candidate *m,int *n,int cap,int q,int v) {
    int i=*n;
    if(i>=cap) {
        if(v<=m[cap-1].score) return;
        i--;
    } else (*n)++;
    while(i && m[i-1].score<v) { m[i]=m[i-1]; i--; }
    m[i].score=v; m[i].q=q;
}
static const int offense[]={0,10,110,660,180,900,1800,3900,24000,
                            720,2600,35000,50000,80000};
static const int defense[]={0,8,90,500,150,700,1400,3100,19500,
                            480,2100,29000,42000,70000};
static inline int priority(int q,int a) {
    Cell *r=&cell[q];
    return offense[r->cat[a]]+defense[r->cat[a^1]]+
           3*r->bonus[a]+2*r->bonus[a^1]+central[q];
}
static inline Set replies(int defender) {
    Set r=blocks(defender^1);
    for(int i=0;i<4;i++) r.b[i]|=st->four[defender].b[i];
    return r;
}

/* Threat-space search. A positive result must survive EVERY legal
 * saving reply. In particular a defender can counter with a four on
 * another line, even when it is far away from the attack. */
typedef struct { U64 key; int depth; } Miss;
static Miss misses[2][65536];
static int kill_nodes,kill_cap;
static int prove(int a,int depth,int threes,int *move) {
    int d=a^1,q,n=0,forced=-1;
    if(expired() || ++kill_nodes>kill_cap) { stop=1; return 0; }
    if(st->win[a]) { if(move) *move=finish(a); return 1; }
    if(st->win[d]>=2) return 0;
    if(st->win[d]) forced=finish(d);
    if(ANY(st->open[a]) && (forced<0 || HAS(st->open[a],forced))) {
        if(move) *move=forced<0?first(st->open[a]):forced;
        return 1;
    }
    if(depth<=0 || (!ANY(st->four[a]) && !(threes && ANY(st->three[a])))) return 0;
    U64 key=st->hash^turn[a];
    Miss *entry=&misses[threes][key&65535];
    if(entry->key==key && entry->depth>=depth) return 0;
    Candidate m[36];
    Set attacks=st->four[a];
    if(threes) for(int i=0;i<4;i++) attacks.b[i]|=st->three[a].b[i];
    EACH(attacks,i,b,q) {
        if(forced>=0 && q!=forced) continue;
        int c=cell[q].cat[a];
        int v=offense[c]+cell[q].bonus[a]+cell[q].bonus[d]+central[q];
        if(c==FOURPLUS) v+=1600;
        insert(m,&n,36,q,v);
    }
    for(int i=0;i<n;i++) {
        q=m[i].q;
        play(q,a);
        int won=0;
        if(!st->win[d] && st->win[a]) {
            if(st->win[a]>1) won=1;
            else {
                int p=finish(a);
                play(p,d);
                won=prove(a,depth-1,threes,NULL);
                undo(p);
            }
        } else if(!st->win[d] && !ANY(st->open[d]) && ANY(st->open[a])) {
            Set r=replies(d);
            int p;
            won=1;
            EACH(r,j,b,p) {
                play(p,d);
                int ok=prove(a,depth-1,threes,NULL);
                undo(p);
                if(!ok) { won=0; break; }
            }
        }
        undo(q);
        if(stop) return 0;
        if(won) { if(move) *move=q; return 1; }
    }
    entry->key=key; entry->depth=depth;
    return 0;
}

/* Scores for mate include distance from the root. Store distances
 * relative to the position so entries survive later calls by the judge. */
enum { EXACT=1, UPPER, LOWER };
typedef struct { U64 key; short value,depth; U8 q,bound,age,pad; } Entry;
#define TT_MASK ((1u<<19)-1)
static Entry tt[TT_MASK+1];
static U8 age;
static int history[2][NN],killer[MAXPLY][2],counter[2][NN+1];
static inline int save_score(int v,int ply) {
    return v>WIN-500?v+ply:v<-WIN+500?v-ply:v;
}
static inline int evaluate(int a) {
    int d=a^1, e=st->eval[a]-st->eval[d];
    e+=(st->eval[a]+st->eval[d])/16;
    return e>18000 ? 18000:e<-18000?-18000:e;
}

/* Look a few checks beyond the static horizon. Only a proved win
 * changes the evaluation. An exhausted local budget means unknown.
 * Prefer compound attacks, then follow newly created local fours. */
static int quick(int a,int left,int last,int *fuel) {
    int d=a^1,p;
    if(st->win[a]) return 1;
    if(st->win[d]>1) return 0;
    int forced=st->win[d]?finish(d):-1;
    if(ANY(st->open[a]) && (forced<0 || HAS(st->open[a],forced))) return 3;
    if(!ANY(st->open[d]) && !ANY(st->four[d]) && ANY(st->three[a])) {
        EACH(st->three[a],i,b,p)
            if(cell[p].cat[a]==FORK && (forced<0 || forced==p)) return 5;
    }
    if(!left || !ANY(st->four[a]) || !*fuel) return 0;
    for(int pass=0;pass<2;pass++) {
        EACH(st->four[a],i,b,p) {
            if(forced>=0 && forced!=p) continue;
            int c=cell[p].cat[a];
            if((c==FOURTHREE)==pass) continue;
            if(pass && forced<0) {
                if(last<0 && c==FOUR) continue;
                if(last>=0 && (abs(p%N-last%N)>4 || abs(p/N-last/N)>4)) continue;
            }
            if(!*fuel) return 0;
            --*fuel;
            play(p,a);
            int z=finish(a),v=0;
            if(z>=0) {
                play(z,d);
                v=quick(a,left-1,p,fuel);
                undo(z);
            }
            undo(p);
            if(v) return v+2;
        }
    }
    return 0;
}
static int root_best,partial,completed;
static U8 checked[NN];
/* Verify a new root favourite against forcing replies. A timeout
 * is inconclusive and must never be stored as a refutation. */
static int refuted(int d,int q) {
    if(checked[q]) return checked[q]==2;
    if(!ANY(st->four[d]) && !ANY(st->three[d])) return 0;
    kill_nodes=0; kill_cap=3200;
    int bad=prove(d,14,0,NULL) || (!stop && prove(d,5,1,NULL));
    if(!stop) checked[q]=bad?2:1;
    else if(kill_nodes>kill_cap && now_ms()<deadline) stop=0;
    return bad;
}

/* Principal variation search. A normal ply costs four units.
 * An obligatory block of a four is free. Late moves get a reduced
 * zero-window probe, then full depth if they improve alpha. */
static int search(int a,int depth,int ply,int alpha,int beta,int last) {
    int d=a^1,pv=beta>alpha+1;
    if(expired()) return 0;
    if(st->win[a]) return WIN-ply;
    if(st->win[d]>1) return -WIN+ply+1;
    if(ply>=MAXPLY-2) return evaluate(a);
    if(st->win[d]) {
        int p=finish(d);
        play(p,a);
        int v=-search(d,depth,ply+1,-beta,-alpha,p);
        undo(p);
        return v;
    }
    if(ANY(st->open[a])) return WIN-ply-2;
    if(st-states>=NN) return 0;
    if(alpha>=WIN-ply-4) return alpha;
    if(beta<=-WIN+ply+3) return beta;
    int danger=ANY(st->open[d])!=0;
    int eval=evaluate(a);
    /* Extend open-three defences by up to two nominal plies.
     * At other leaves, check tactical wins before static evaluation. */
    if(depth<=0 && (!danger || depth<=-8)) {
        if(!danger && (ANY(st->four[a]) || ANY(st->three[a]))) {
            int fuel=pv?18:6;
            int distance=quick(a,5,-1,&fuel);
            if(distance) return WIN-ply-distance+1;
        }
        return eval;
    }
    U64 k=st->hash^turn[a];
    Entry *e=&tt[k&TT_MASK];
    int hashmove=-1,original=alpha;
    if(e->key==k && e->bound) {
        hashmove=e->q;
        if(ply && e->depth>=depth && !pv) {
            int v=save_score(e->value,-ply);
            if(e->bound==EXACT || (e->bound==LOWER?v>=beta:v<=alpha)) return v;
        }
    }
    if(ply==0 && root_best>=0) hashmove=root_best;
    Candidate moves[NN];
    int n=0,q;
    if(danger) {
        Set def=blocks(d), all=def;
        for(int i=0;i<4;i++) all.b[i]|=st->four[a].b[i];
        EACH(all,i,b,q) {
            int sc=priority(q,a)+(HAS(def,q)?30000:0);
            if(q==hashmove) sc+=500000;
            insert(moves,&n,NN,q,sc);
        }
        if(!n) return -WIN+ply+3;
    } else {
        int cap=ply==0?32:pv?16:depth>=20?12:depth>=9?9:6;
        EACH(st->active,i,b,q) {
            if(board[q]) continue;
            int sc=priority(q,a)+history[a][q];
            if(q==hashmove) sc+=500000;
            else if(q==killer[ply][0]) sc+=1200;
            else if(q==killer[ply][1]) sc+=600;
            if(q==counter[a][last]) sc+=950;
            insert(moves,&n,cap,q,sc);
        }
        if(!n) return 0;
    }
    int best=-INF,choice=-1;
    for(int i=0;i<n;i++) {
        q=moves[i].q;
        int c=cell[q].cat[a],o=cell[q].cat[d];
        int attack=c>=THREE;
        int important=attack || o>=THREE || danger;
        int cost=danger?3:4;
        if(c>=FOUR) cost=c==FOUR?5:4;
        else if(attack) cost=3;
        int next=depth-cost,red=0;
        if(i && !danger && (ply || i>=4) && best>-WIN+500) {
            if(!pv && !important && depth<=4 && i>=3 && eval+200<=alpha) continue;
            if(depth>4) {
                red=i>=7?9:i>=4?6:i>=2?4:2;
                if(!pv) red+=2;
                if(!ply) red-=3;
                if(important) red-=2;
                if(c==FOURTHREE || c==FORK || o==FOURTHREE || o==FORK) red-=4;
                if(red>next) red=next;
                if(red<0) red=0;
            }
        }
        play(q,a);
        int v;
        if(!i) v=-search(d,next,ply+1,-beta,-alpha,q);
        else {
            v=-search(d,next-red,ply+1,-alpha-1,-alpha,q);
            if(!stop && red && v>alpha)
                v=-search(d,next,ply+1,-alpha-1,-alpha,q);
            if(!stop && v>alpha && v<beta)
                v=-search(d,next,ply+1,-beta,-alpha,q);
        }
        if(!ply && !stop && v>best && v>-WIN+500 && refuted(d,q))
            v=-WIN+ply+12;
        undo(q);
        if(stop) return 0;
        if(v>best) {
            best=v; choice=q;
            if(!ply) partial=q;
        }
        if(v>alpha) {
            alpha=v;
            if(alpha>=beta) {
                if(!danger && c<THREE) {
                    if(killer[ply][0]!=q) {
                        killer[ply][1]=killer[ply][0]; killer[ply][0]=q;
                    }
                    counter[a][last]=q;
                    int bonus=depth*depth/10+1;
                    if(bonus>350) bonus=350;
                    history[a][q]+=bonus*(2000-history[a][q])/2000;
                    for(int j=0;j<i;j++) {
                        int p=moves[j].q;
                        history[a][p]-=bonus*(1000+history[a][p])/2000;
                    }
                }
                break;
            }
        }
        if(best>=WIN-ply-4) break;
    }
    if(!ply) completed=choice;
    if(e->age!=age || e->depth<=depth+4 || pv) {
        e->key=k; e->value=(short)save_score(best,ply);
        e->depth=(short)depth; e->q=(U8)choice; e->age=age;
        e->bound=best>=beta ? LOWER : best<=original ? UPPER : EXACT;
    }
    return best;
}


static int choose(int a,int stones,double start) {
    int d=a^1, q=-1, best=-1;
    if(!stones) return MID;
    if(stones==NN) return -1;
    if(st->win[a]) return finish(a);
    if(st->win[d]) return finish(d);
    if(ANY(st->open[a])) return first(st->open[a]);
    int max=-1;
    for(int p=0;p<NN;p++) if(!board[p]) {
        int v=priority(p,a);
        if(v>max) { max=v; best=p; }
    }
    if(ANY(st->open[d])) {
        Set s=blocks(d);
        if(ANY(s)) best=first(s);
    }
    /* Time limits are cumulative and include table initialization. */
    stop=nodes=0;
    if(ANY(st->four[a]) || ANY(st->three[a])) {
        kill_nodes=0; kill_cap=50000;
        deadline=start+MOVE_MS*0.06;
        if(prove(a,22,0,&q)) return q;
        kill_nodes=stop=0; kill_cap=150000;
        deadline=start+MOVE_MS*0.17;
        for(int i=2;i<=9 && !stop;i++) if(prove(a,i,1,&q)) return q;
    }
    age++;
    memset(checked,0,sizeof(checked));
    memset(history,0,sizeof(history));
    memset(killer,-1,sizeof(killer));
    memset(counter,-1,sizeof(counter));
    deadline=start+MOVE_MS*0.97;
    stop=0; root_best=-1;
    for(int dep=1;dep<=30;dep++) {
        partial=completed=-1;
        int v=search(a,dep*4,0,-INF,INF,NN);
        if(stop) {
            if(partial>=0 && checked[partial]!=2) best=partial;
            break;
        }
        if(completed<0) break;
        best=root_best=completed;
#ifdef TRACE
        fprintf(stderr,"d%d %d,%d v%d n%d %.2f ms\n",dep,best%N,best/N,v,nodes,now_ms()-start);
#endif
        if(abs(v)>WIN-500 || now_ms()>=start+MOVE_MS*0.82) break;
    }
    return best;
}
Move choose_move(const int b[BOARD_SIZE][BOARD_SIZE], int player) {
    double start=now_ms();
    init();
    int stones=load(b);
    int p=choose(player==WHITE,stones,start);
    Move m;
    m.row=p<0?-1:p/N;
    m.col=p<0?-1:p%N;
    return m;
}

/* Optional local protocol. All coordinates in commands are x,y
 * (column,row) starting at 0. BOARD accepts x,y or x,y,colour. */
#ifdef LOCAL_TEST
static int position[N][N];
static int record_move(int x,int y,int colour) {
    if((unsigned)x>=N || (unsigned)y>=N || position[y][x] ||
       (colour!=BLACK && colour!=WHITE)) return 0;
    position[y][x]=colour;
    return 1;
}
int main(void) {
    static char line[65536];
    int me=WHITE;
    while(fgets(line,sizeof(line),stdin)) {
        char *cmd=strtok(line," \t\r\n");
        if(!cmd) continue;
        for(char *p=cmd;*p;p++) *p=(char)toupper((unsigned char)*p);
        if(!strcmp(cmd,"END") || !strcmp(cmd,"QUIT") || !strcmp(cmd,"EXIT")) break;
        if(!strcmp(cmd,"START") || !strcmp(cmd,"BEGIN") || !strcmp(cmd,"RESTART")) {
            memset(position,0,sizeof(position));
            if(!strcmp(cmd,"RESTART")) {
                me=WHITE;
                puts("OK"); fflush(stdout); continue;
            }
            me=BLACK;
        } else if(!strcmp(cmd,"TURN") || !strcmp(cmd,"BOARD")) {
            int single=cmd[0]=='T', count=0,nb=0,nw=0,bad=0;
            if(!single) memset(position,0,sizeof(position));
            char *token;
            while((token=strtok(NULL," \t\r\n"))!=NULL) {
                int x,y,c;
                int k=sscanf(token,"%d,%d,%d",&x,&y,&c);
                if(single) c=me==WHITE ? BLACK:WHITE;
                else if(k==2) c=count%2 ? WHITE:BLACK;
                if(k<2 || !record_move(x,y,c)) { bad=1; break; }
                nb+=c==BLACK; nw+=c==WHITE;
                count++;
                if(single) break;
            }
            if(bad || (single && !count)) { puts("ERROR"); fflush(stdout); continue; }
            if(!single) me=nb>nw ? WHITE:BLACK;
        } else continue;
        Move m=choose_move((const int (*)[N])position,me);
        record_move(m.col,m.row,me);
        printf("%d,%d\n",m.col,m.row);
        fflush(stdout);
    }
    return 0;
}
#endif

