#!/usr/bin/env python3
"""Independent verification for the #282 7/b scan.

1. Exact big-integer odd-greedy vs C++ dump for all valid b<=20000.
2. Python prime-power slot tracker (independent implementation) replays
   every record b and the maximum b from results/summary.json.
3. Summary internal consistency.
4. Negative controls (--self-test included by default): a broken tracker
   and tampered summary/record must be rejected.
"""
import json, subprocess, sys
from math import gcd

def exact(a,b):
    traj=[a]; terms=0
    while True:
        if a==1: return terms+1,traj
        q=(b+a-1)//a; u=q if q&1 else q+1; ap=a*u-b; terms+=1
        if ap==0: return terms,traj
        g=gcd(ap,b*u); a,b=ap//g,(b*u)//g; traj.append(a)
        assert terms<500

def primes_upto(n):
    s=[True]*(n+1); r=[]
    for i in range(2,n+1):
        if s[i]:
            r.append(i)
            if i*i<=n:
                step=i; start=i*i
                s[start:n+1:step]=[False]*(((n-start)//step)+1)
    return r

# Python slot tracker: residue of B modulo p^E for primes p<=5000,
# E maximal with p^E < 10^18; precision drops by v_p(a)+v_p(g) per step.
SLOTS=[]
for p in primes_upto(5000):
    e=0; m=1
    while m<10**18//p: m*=p; e+=1
    SLOTS.append((p,e,m))
SLOT_IDX={p:i for i,(p,e,m) in enumerate(SLOTS)}

def vp(n,p):
    c=0
    while n%p==0: n//=p; c+=1
    return c

def capped_val(res,e,p,v):
    if e==0: return None,0
    lim=min(e,v+1)
    if res%(p**lim)!=0:
        c=vp(res,p) if res else lim
        return min(c,v+1),min(c,v+1)
    if lim==v+1: return v+1,v+1
    return None,e

def slot_track(a,b):
    r=[b%m for _,_,m in SLOTS]; e=[ee for _,ee,_ in SLOTS]
    traj=[a]; terms=0
    while True:
        if a==1: return terms+1,traj
        # B mod 2a by CRT
        mod=2*a; rem=0; cur=1; tmp=mod
        fac={}
        d=2
        while d*d<=tmp:
            while tmp%d==0: fac[d]=fac.get(d,0)+1; tmp//=d
            d+=1 if d==2 else 2
        if tmp>1: fac[tmp]=fac.get(tmp,0)+1
        for p,v in fac.items():
            i=SLOT_IDX[p]; assert e[i]>=v, ('ap precision',p)
            q=p**v; res=r[i]%q
            t=((res-rem)%q)*pow(cur,-1,q)%q; rem+=cur*t; cur*=q
        ap=(a-rem)%mod; terms+=1
        if ap==0: return terms,traj
        # g
        g=1; tmp=ap; fac={}
        d=2
        while d*d<=tmp:
            while tmp%d==0: fac[d]=fac.get(d,0)+1; tmp//=d
            d+=1 if d==2 else 2
        if tmp>1: fac[tmp]=fac.get(tmp,0)+1
        for p,v in fac.items():
            if p==2: continue
            i=SLOT_IDX[p]
            vB,lbB=capped_val(r[i],e[i],p,v)
            va=vp(a,p); eu=e[i]-va; assert eu>=0
            mod_e=p**e[i]; R=(r[i]+ap)%mod_e
            if eu>0:
                mod_eu=p**eu; a0=a//p**va
                u_res=((R//p**va)%mod_eu)*pow(a0,-1,mod_eu)%mod_eu
            else: u_res=0
            vU,lbU=capped_val(u_res,eu,p,v)
            if lbB+lbU>=v: expg=v
            elif vB is not None and vU is not None: expg=min(v,vB+vU)
            else: raise AssertionError(('g precision',p,b,traj))
            g*=p**expg
        a_next=ap//g
        for i,(p,_,_) in enumerate(SLOTS):
            va=vp(a,p); vg=vp(g,p); enew=e[i]-va-vg
            assert enew>=0, ('slot precision',p)
            mod_e=p**e[i]; R=(r[i]+ap)%mod_e
            eug=enew+vg; mod_eug=p**eug; a0=a//p**va
            u_res=((R//p**va)%mod_eug)*pow(a0,-1,mod_eug)%mod_eug if mod_eug>1 else 0
            prod=(r[i]%mod_eug)*u_res%mod_eug if mod_eug>1 else 0
            assert prod%(p**vg)==0
            mod_en=p**enew; g0=g//p**vg
            r[i]=((prod//p**vg)%mod_en)*pow(g0,-1,mod_en)%mod_en if mod_en>1 else 0
            e[i]=enew
        a=a_next; traj.append(a)
        assert terms<500

def check_summary(s):
    hist={int(k):v for k,v in s['histogram'].items()}
    assert sum(hist.values())==s['valid'], 'hist sum'
    assert all(L%2==1 for L in hist), 'odd lengths'
    assert s['unresolved']==0
    assert s['best_length']==max(hist)
    firsts={int(k):v for k,v in s['first_occurrence'].items()}
    assert firsts[s['best_length']]==s['best_b']
    rec=s['records']
    assert all(rec[i]['length']<rec[i+1]['length'] for i in range(len(rec)-1))
    assert all(rec[i]['b']<rec[i+1]['b'] for i in range(len(rec)-1))
    for r in rec: assert firsts[r['length']]==r['b']
    return True

def main():
    # 1 exact vs dump
    out=subprocess.check_output(['./scan282','--dump','11','20000'],text=True)
    n=0
    for line in out.splitlines():
        parts=list(map(int,line.split())); b,L,flag,traj=parts[0],parts[1],parts[2],parts[3:]
        assert flag==0
        Le,te=exact(7,b)
        assert (L,traj)==(Le,te), (b,L,traj,Le,te)
        n+=1
    print(f'exact-vs-dump PASS n={n} b<=20000')
    # slot tracker vs exact on same range (sample every 37th + records small)
    m=0
    for b in range(11,20001,2):
        if b%7==0 or b%37: continue
        assert slot_track(7,b)==exact(7,b), b; m+=1
    print(f'python-slot-vs-exact PASS n={m}')
    # 2/3 summary + record replay
    s=json.load(open('results/summary.json'))
    check_summary(s); print('summary consistency PASS')
    for r in s['records']:
        L,traj=slot_track(7,r['b'])
        assert L==r['length'], (r,L,traj)
        print(f"record replay PASS b={r['b']} length={L} traj={traj}")
    # 4 negative controls
    # broken exact: parity of u flipped
    def broken(a,b):
        traj=[a];terms=0
        while True:
            if a==1:return terms+1,traj
            q=(b+a-1)//a; u=q if not q&1 else q+1; ap=a*u-b;terms+=1
            if ap<=0:return terms,traj
            g=gcd(ap,b*u);a,b=ap//g,(b*u)//g;traj.append(a)
            if terms>50:return -1,traj
    disagree=sum(1 for b in range(11,2000,2) if b%7 and broken(7,b)!=exact(7,b))
    assert disagree>100, disagree
    print(f'negative control broken-tracker disagrees on {disagree} cases PASS')
    bad=json.loads(json.dumps(s)); bad['histogram']['3']+=1
    try:
        check_summary(bad); raise SystemExit('tampered hist not rejected')
    except AssertionError:
        print('negative control tampered histogram rejected PASS')
    bad2=json.loads(json.dumps(s)); bad2['records'][-1]['length']+=2
    try:
        for r in bad2['records']:
            L,_=slot_track(7,r['b']); assert L==r['length']
        raise SystemExit('tampered record not rejected')
    except AssertionError:
        print('negative control tampered record rejected PASS')
    print('ALL VERIFY PASS')

if __name__=='__main__':
    main()
