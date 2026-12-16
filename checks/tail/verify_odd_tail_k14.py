#!/usr/bin/env python3
"""Exact A2 Part IV finite policy, computed independently from the manuscript code.

python3 -B verify_odd_tail_k14.py
python3 -B verify_odd_tail_k14.py --k 14
The main run has no dependency on the frozen manuscript or on prior programs.
"""
import argparse
from collections import Counter
import csv
from functools import cache
import hashlib
import json
from math import comb, isqrt
from pathlib import Path

FIELDS = 'policy k N M maximum edges margin s1 s2 s3'.split()
KEYS = ['ordinary','high','mixed','bipartite','t2','t3','t4','t5','t6']
TYPES = [(1,0,False),(1,0,True),(1,1,False),(0,0,False)] + [
    (t,0,False) for t in range(2,7)]
LABEL = dict(zip(TYPES, KEYS))


def fg(k, n):
    assert n >= 0
    if n <= 2*k:
        return comb(n,2)
    if n < 4*k:
        v = k*(2*k-1) + comb(n-2*k+1,2)
        if n >= 4*k-2:
            assert v == (n//2)*((n+1)//2)
        return v
    return (n//2)*((n+1)//2)


def pack(z, width, limit):
    # Deduct the compulsory empty slots, including the last incomplete block.
    return z - (width-limit)*(z//width) - max(0, z%width-limit)


@cache
def diagonal(length, width):
    # Prefix sums of the numbers of permissible starts. length=R-1.
    return sum(pack(i, width, 2) for i in range(1,length+1))


@cache
def templates(k,t,j,H):
    S = 2*t+j+H+1
    if t:
        return [(h,2*t+j+h,2*k-1-t-j-h,2*k+1-t-j,1) for h in (H,H+1)]
    assert H%2 == 0
    return [(H,S,y-1-H,y+1,2) for y in range(2*k-6,2*k)]


def path_table(k,t,j,H):
    rows = []
    cap = (8*k+1) if t else 6*k
    for h,s,R,start,step in templates(k,t,j,H):
        for excess in range(0,cap-s-start,step):
            p = start+excess
            z = p+1
            g = h+2+excess
            assert g == p-R and R > 0 and z+s <= cap
            E = p + diagonal(R-1, g//2+2)
            if t:
                D = 3+excess
                # Each block of width D+i loses i possible incidences.
                loss = s*z
                for i in range(1,h+1):
                    count, rest = divmod(z,D+i)
                    loss -= i*count + max(0,rest-D)
                if t >= 2:
                    loss = min(loss,z*(3+h//2))
            else:
                loss = z*(1+H//2)
                assert (p-(R+H+1))%2 == 1
            assert 0 <= loss <= s*z
            ext = pack(z,g+3,3 if t==1 else 2)
            rows.append((s+z,z,E+loss,ext))
    return sorted(rows)


def threshold(k,n,prev,t,j,high,H,padded):
    S = 2*t+j+H+1
    trial = templates(k,t,j,H)
    lower = max(S+1, max((S if padded else s)+(R+3)//2 for h,s,R,_,_ in trial))
    c = 2 if not t else 2*t+j+1
    A = 1 if not t or j else 2
    B = (H+5 if not j else 8) if t==1 else 4
    rhs = (H+1)*(n-c)
    # (d-A)(2d-B)>rhs iff 4d > 2A+B+sqrt((2A-B)^2+8rhs)
    # on this positive branch. In the high case this yields a safe upper end.
    d = max(lower, (2*A+B+isqrt((2*A-B)**2+8*rhs))//4+1)
    def enough(v):
        pivot = max(v, -((-2*(prev+v))//n)) if high else v
        return (pivot-A)*(2*v-B) > rhs
    if high:
        while d > lower and enough(d-1):
            d -= 1
    assert enough(d) and (d == lower or not enough(d-1))
    assert d >= S+1 and n >= S+4
    return d


def coupling(k,empty):
    # Max-plus convolution at exact total order, no monotonicity of F assumed.
    N = 8*k+1
    F = {0: empty}
    for s in range(4*k,6*k-1):
        r = N-s
        F[s] = (s//2)*((s+1)//2)+r+fg(k,r)+max(0,(5*k+1-s)*(s-4*k))
    layer = {0: (0,())}
    for _ in range(3):
        next_layer = {}
        for total,(value,wit) in layer.items():
            for s,cost in F.items():
                key = total+s
                if key <= 2*N+8 and (key not in next_layer or value+cost > next_layer[key][0]):
                    next_layer[key] = value+cost, wit+(s,)
        layer = next_layer
    best, triple = max(layer.values())
    assert sum(triple) <= 2*N+8 and sum(F[i] for i in triple) == best
    return F,best,sorted(triple)


class Sweep:
    def __init__(self,k,padded=False):
        assert __debug__ and 13 <= k <= 100
        self.k, self.padded = k,padded
        self.M = [fg(k,i) for i in range(4*k)]
        self.cases, self.ds, self.tables, self.orders = {}, {}, {}, []
        self.stats, self.lows = Counter(), {}

    def low(self,key,val,row):
        if key not in self.lows or val < self.lows[key][0]:
            self.lows[key] = val,row

    def verify_inputs(self,n,t,j,high,H,d):
        k = self.k
        S = 2*t+j+H+1
        key = (n,t,j,high,H)
        self.ds[key] = d
        self.stats['thresholds'] += 1
        row = (k,*key,d)
        self.low('padding_slack',n-S-4,row)
        for h,s,R,_,_ in templates(k,t,j,H):
            q = n-s
            sigma0 = min(q,2*(d-s))
            sigma = min(q,2*max(3,d-s))
            assert R > 0 and q >= 5 and sigma >= max(5,R+2) and sigma0 >= R+2, row
            if self.padded:
                assert 2*(d-S) >= R+2
            if 2*(d-S) < R+2:
                assert t and h == H and s == S-1
                self.stats['stronger_failures'] += 1
                self.low('first_stronger_failure',k,(*row,h,s,R))
            desc = (*row,h,s,R)
            self.low('q',q,desc)
            self.low('R',R,desc)
            self.low('d_minus_s',d-s,desc)
            self.low('sigma_raw',sigma0,desc)
            self.low('sigma_connectivity',sigma,desc)
            self.low('slack_raw',sigma0-R-2,desc)
            self.stats['actual_deletions'] += 1
            self.stats['bipartite_targets' if not t else ('H' if H==h else 'H+1')] += 1

    def case(self,n,t,j,high):
        k, M = self.k,self.M
        value = fg(k,n)
        if t >= 2:
            value = min(value,M[n-1]+(2*n)//(2*t+1))
        menu = range(4,min(24,2*k-8)+1) if k < 40 else (12,16,20)
        for H in menu:
            S = 2*t+j+H+1
            u = S+2
            if (not t and H%2) or n-u < 2 or H+t+j+3 >= 2*k+1:
                continue
            d = threshold(k,n,M[n-1],t,j,high,H,self.padded)
            self.verify_inputs(n,t,j,high,H,d)
            candidate = M[n-1]+d-1
            if candidate >= value:
                self.stats['delete_prunes'] += 1
                continue
            for b in range(max(u+1,d+1),(n+u)//2+1):
                a = b-u
                assert 0 < b < n and 0 < n-a < n
                extra = min(M[b]-(S-3+H//2),a*(b+u-1)//2)
                candidate = max(candidate,M[n-a]+extra)
            if candidate >= value:
                self.stats['separator_prunes'] += 1
                continue
            key = t,j,H
            if key not in self.tables:
                rows = path_table(k,t,j,H)
                self.tables[key] = rows
                self.stats['used_tables'] += 1
                self.stats['path_rows'] += len(rows)
            self.stats['path_trials'] += 1
            for used,z,fixed,rate in self.tables[key]:
                if used > n:
                    break
                charge = M[n-z]+fixed+(n-used)*rate
                if candidate < charge:
                    candidate = charge
            value = min(value,candidate)
        self.cases[n,t,j,high] = value
        self.stats['graph_cases'] += 1
        return value

    def run(self):
        k = self.k
        N = 8*k+1
        for n in range(4*k,N+1):
            M = self.M
            assert len(M)==n
            by = {LABEL[t,j,high]:self.case(n,t,j,high)
                  for t,j,high in TYPES if (t or n<=6*k) and (k<40 or not (high or j))}
            tri = by['ordinary']
            if k < 40:
                tri = max(min(tri,by['mixed']),min(tri,by['high']))
            split = max(M[i]+M[n-i] for i in range(1,n))
            large = M[n-1]+(2*n)//15
            val = max(split,large,tri,by.get('bipartite',0),*(by['t'+str(t)] for t in range(2,7)))
            self.orders.append([k,n,val,split,large,tri]+[by.get(key,'') for key in KEYS])
            M.append(val)
            self.stats['orders'] += 1
        self.F,best,triple = coupling(k,self.M[N])
        self.result = ['S-only' if self.padded else 'main', k,N,self.M[N],best,comb(N,2),comb(N,2)-best,*triple]
        diagonal.cache_clear()
        templates.cache_clear()
        return self.result

    def digest(self):
        return {name:hashlib.sha256(repr(sorted(x.items())).encode()).hexdigest()
                for name,x in [('thresholds',self.ds),('cases',self.cases),('tables',self.tables)]}


def write_csv(path,fields,rows):
    with Path(path).open('w',newline='') as f:
        out = csv.writer(f,lineterminator='\n')
        out.writerow(fields)
        out.writerows(rows)


def sweep(padded=False, compare=None):
    prefix = 'sensitivity' if padded else 'main'
    numbers, entries, detail, totals, minima = [], [], {}, Counter(), {}
    for k in range(14,100):
        run = Sweep(k,padded)
        row = run.run()
        assert row[6] > 0, row
        if compare:
            compare(run)
        numbers.append(row)
        entries.extend(run.orders)
        totals.update(run.stats)
        for key, item in run.lows.items():
            if key not in minima or item[0] < minima[key][0]:
                minima[key] = item
        detail[k] = dict(counts=run.stats,digests=run.digest())
        print(*row,flush=True)
    write_csv(prefix+'_results.csv', FIELDS,numbers)
    write_csv(prefix+'_induction.csv',['k','n','M','split','t7plus','triangle',*KEYS],entries)
    result = dict(totals=totals,minima=minima,by_k=detail)
    Path(prefix+'_coverage.json').write_text(json.dumps(result,indent=2)+'\n')
    print('total',dict(totals),'minima',minima)
    print('min margin',min(numbers,key=lambda x:x[6]),'max margin',max(numbers,key=lambda x:x[6]))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be active')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--k',type=int,choices=range(13,101))
    arg = parser.parse_args()
    if arg.k:
        trial = Sweep(arg.k)
        print(*trial.run())
        print(trial.stats, trial.lows)
    else:
        sweep()
