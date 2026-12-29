#!/usr/bin/env python3
"""Merge chunk files from scan282 into results/summary.{json,txt}."""
import glob, json, re, sys
from collections import Counter

def parse(path):
    d={}
    for line in open(path):
        parts=line.split()
        if not parts: continue
        k=parts[0]
        if k in ('lo','hi','valid','dual_flagged','fallback_resolved','unresolved'):
            d[k]=int(parts[1])
        elif k=='mode': d[k]=parts[1]
        elif k=='best': d['best']=int(parts[1]); d['bestb']=int(parts[3])
        elif k in ('hist','firsts','flagcodes'):
            d[k]={int(x.split(':')[0]):int(x.split(':')[1]) for x in parts[1:]}
        elif k=='cand':
            d[k]=[(int(x.split(':')[0]),int(x.split(':')[1])) for x in parts[1:]]
        elif k=='unresolved_list':
            d[k]=[int(x) for x in parts[1:]]
    return d

def expected_valid(lo,hi):
    def cnt(n):
        if n<11: return 0
        odd=(n+1)//2-5            # odd b in [11,n]
        mult7=n//14               # odd multiples of 7 up to n (7,21,...); 7<11 excluded below
        mult7=max(0,mult7-0)      # 7 itself is <11: subtract if counted
        # odd multiples of 7 in [11,n]: 21,35,... count = floor((n-21)/14)+1 if n>=21
        mult7=0 if n<21 else (n-21)//14+1
        return odd-mult7
    return cnt(hi)-cnt(lo-1)

def main(prefix='results/chunk', lo=11, hi=10**9, out='results/summary'):
    files=sorted(glob.glob(prefix+'-*.txt'),
                 key=lambda p:int(re.search(r'-(\d+)-(\d+)\.txt$',p).group(1)))
    chunks=[parse(f) for f in files]
    assert chunks, 'no chunks'
    # coverage
    cur=lo
    for c in chunks:
        assert c['lo']==cur, (c['lo'],cur)
        assert c['unresolved']==0 and not c.get('unresolved_list'), c
        assert c['valid']==expected_valid(c['lo'],c['hi']), (c['lo'],c['valid'])
        assert sum(c['hist'].values())==c['valid']
        cur=c['hi']+1
    assert cur==hi+1, (cur,hi)
    hist=Counter(); firsts={}; cand=[]
    valid=dual=fb=0; flagcodes=Counter()
    for c in chunks:
        hist.update(c['hist']); valid+=c['valid']
        dual+=c['dual_flagged']; fb+=c['fallback_resolved']
        flagcodes.update(c.get('flagcodes',{}))
        for L,b in c['firsts'].items():
            if L not in firsts: firsts[L]=b
        cand+=c['cand']
    assert valid==expected_valid(lo,hi)
    assert sum(hist.values())==valid
    assert all(L%2==1 for L in hist), 'lengths must be odd for numerator 7'
    best=max(hist); bestb=firsts[best]
    assert cand and max(L for _,L in cand)==best
    assert min(b for b,L in cand if L==best)==bestb
    # records from first occurrences sorted by b
    records=[]; run=0
    for L,b in sorted(firsts.items(), key=lambda kv:kv[1]):
        if L>run:
            records.append({'b':b,'length':L}); run=L
    assert records[-1]=={'b':bestb,'length':best}
    summary={
      'problem':282,'numerator':7,'lo':lo,'hi':hi,'valid':valid,
      'dual_flagged':dual,'fallback_resolved':fb,'unresolved':0,
      'flagcodes':{str(k):v for k,v in sorted(flagcodes.items())},
      'histogram':{str(k):hist[k] for k in sorted(hist)},
      'first_occurrence':{str(k):firsts[k] for k in sorted(firsts)},
      'records':records,'best_length':best,'best_b':bestb,
      'chunks':len(chunks),
    }
    json.dump(summary,open(out+'.json','w'),indent=2)
    with open(out+'.txt','w') as f:
        f.write(f"Erdos #282 odd-greedy lengths for 7/b, {lo}<=b<={hi}, b odd, gcd(b,7)=1\n")
        f.write(f"valid={valid} dual_flagged={dual} fallback_resolved={fb} unresolved=0 chunks={len(chunks)}\n")
        f.write(f"max_length={best} first_at_b={bestb}\n")
        f.write("histogram length:count\n")
        for L in sorted(hist): f.write(f"{L}:{hist[L]}\n")
        f.write("records b:length\n")
        for r in records: f.write(f"{r['b']}:{r['length']}\n")
        f.write("first_occurrence length:b\n")
        for L in sorted(firsts): f.write(f"{L}:{firsts[L]}\n")
    print(json.dumps(summary,indent=2))

if __name__=='__main__':
    main(*(sys.argv[1:2] or []))
