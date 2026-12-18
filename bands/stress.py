"""Exact checks for Central-bands.md. Run python -B bands/stress.py.

Compute W_h directly by integer maximum closure, independent of the
auxiliary product and all Y values. At each point x choose two levels
0 <= b_x <= a_x <= h with a_x - b_x <= 1. Require a_x <= b_y on covers
x < y. The selected set a_x > b_x has height <= h by telescoping.
Conversely take b_x as the maximum number of selected predecessors
along a chain, a_x as that value plus the selection bit. The indicators
of a_x >= k and b_x >= k for k=1,...,h give a maximum-closure network
with weights +mass(x) and -mass(x). A feasible family and matching flow
bound certify the exact answer. Small instances are also brute-forced.

Local witnesses use integer weights, normalized upon forming probabilities.
Nonnegative flow with divergence mass*Y and only tight upward edges
certifies least squared norm by the first-order convexity inequality.
Auxiliary flows are checked only in their stated range, 4*(h-1) <= S.
This is a finite diagnostic, not a test of all products or an asymptotic proof.
"""
from collections import deque
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import comb, prod
from pathlib import Path
import json


def factor(weights, score, edges):
    p = [Q(v, sum(weights)) for v in weights]
    incoming, outgoing = [[Q(0)] * len(p) for _ in range(2)]
    for i, j, f in edges:
        assert i < j and f >= 0 and score[j] - score[i] >= 1
        assert not f or score[j] - score[i] == 1
        incoming[j] += f
        outgoing[i] += f
    assert all(a-b == w*y for a, b, w, y in zip(incoming, outgoing, weights, score))
    return weights, tuple(map(Q, score)), edges


def chain(weights):
    m = Q(sum(i*w for i, w in enumerate(weights)), sum(weights))
    y = [i-m for i in range(len(weights))]
    return factor(weights, y, [(i, i+1, -sum(w*z for w, z in zip(weights[:i+1], y)))
                               for i in range(len(weights)-1)])


def star(k):
    return factor([1]*(k+1), [-Q(k,k+1)] + [Q(1,k+1)]*k,
                  [(0, i, Q(1,k+1)) for i in range(1,k+1)])


F = {
    "star3": star(3), "star4": star(4), "chain2": chain([1]*2),
    "chain3": chain([1]*3), "chain7": chain([1]*7), "chain11": chain([1]*11),
    "weighted": chain([1, 2, 9, 1]), "skew": chain([1, 12]),
    "isolated": factor([1]*3, [-Q(1,2), Q(1,2), 0], [(0, 1, Q(1,2))]),
    # A connected chain with an extra leaf. The edge 0 < 4 is slack.
    "bent": factor([1]*5, [-Q(3,2), -Q(1,2), Q(1,2), Q(3,2), 0],
                   [(0, 1, Q(3,2)), (1, 2, 2), (2, 3, Q(3,2)), (0, 4, 0)]),
}


def build(names):
    factors = [F[key] for key in names]
    states = list(product(*(range(len(f[0])) for f in factors)))
    idx = {x: i for i, x in enumerate(states)}
    w, y, moves = [], [], []
    for i, x in enumerate(states):
        weight = prod(f[0][v] for f, v in zip(factors, x))
        w.append(weight)
        y.append(sum(f[1][v] for f, v in zip(factors, x)))
        for k, (f, v) in enumerate(zip(factors, x)):
            for a, b, amount in f[2]:
                if a == v:
                    j = idx[x[:k]+(b,)+x[k+1:]]
                    assert i < j
                    moves.append((i, j, Q(amount)*(weight//f[0][v])))
    return w, y, moves


def levels(moves, selected):
    lengths = [int(t) for t in selected]
    for i, j, _ in moves:
        lengths[j] = max(lengths[j], lengths[i]+int(selected[j]))
    return lengths


def height(w, moves, selected):
    return max(levels(moves, selected))


def optimize(w, moves, h):
    n = len(w)
    source, sink = 2*n*h, 2*n*h+1
    adj = [[] for _ in range(sink+1)]
    cap = []
    inf = h*sum(w)+1

    def arc(i, j, amount=inf):
        a = len(cap)
        adj[i].append((j,a))
        adj[j].append((i,a+1))
        cap.extend([amount,0])

    for k in range(h):
        base = 2*n*k
        for i, v in enumerate(w):
            a, b = base+i, base+i+n
            arc(source,a,v)
            arc(b,sink,v)
            arc(b,a)
            if k:
                arc(a,b-2*n)
        for i, j, _ in moves:
            arc(base+i,base+n+j)

    def push(i, limit):
        if i == sink:
            return limit
        while pos[i] < len(adj[i]):
            j, e = adj[i][pos[i]]
            if cap[e] and depth[i]+1 == depth[j]:
                z = push(j, min(limit, cap[e]))
                if z:
                    cap[e] -= z
                    cap[e^1] += z
                    return z
            pos[i] += 1
        return 0

    flow = 0
    while True:
        depth = [-1]*len(adj)
        depth[source] = 0
        todo = deque([source])
        while todo:
            i = todo.popleft()
            for j, e in adj[i]:
                if cap[e] and depth[j] == -1:
                    depth[j] = depth[i]+1
                    todo.append(j)
        if depth[sink] < 0:
            break
        pos = [0]*len(adj)
        while delta := push(source,inf):
            flow += delta
    chosen = [sum(int(depth[i+2*n*k]>=0)-int(depth[i+n+2*n*k]>=0)
                  for k in range(h)) for i in range(n)]
    assert set(chosen) <= {0,1} and height(w,moves,chosen) <= h
    assert sum(x*y for x,y in zip(w,chosen)) == inf-1-flow
    return inf-1-flow, chosen


def lifted(w, y, moves, h, opt, S, band, chosen):
    a = Q(h-1,2)
    n = len(w)
    incoming, outgoing = [[Q(0)]*n for _ in range(2)]
    for i,j,f in moves:
        incoming[j] += f
        outgoing[i] += f
    D = [(i+o)/(2*p) for i,o,p in zip(incoming,outgoing,w)]
    assert sum(x*p for x,p in zip(D,w)) == sum(w)*S
    assert all(i-o == p*z for i,o,p,z in zip(incoming,outgoing,w,y))
    d = [max(v,S/4) for v in D]

    @lru_cache(None)
    def r(t,c):
        ans = 1/(t+a/2)
        j = abs(c)
        while j < a:
            ans *= (2*t-j-1)/(2*t+j)
            j += 1
        assert 0 < ans <= 4/S
        return ans

    prev = [Q(0)]*n
    cross = wrong = lost = positive = eta = cut = Q(0)
    middle = 0
    antichain = [h-l if v else -1 for l,v in zip(levels(moves,chosen),chosen)]
    covered = deficit = Q(0)
    bands = {}
    for k in range(h):
        c = k-a
        I = prev
        O = [Q(0)]*n
        prev = []
        for i,p in enumerate(w):
            assert I[i] == p*(1-(d[i]-c/2)*r(d[i],c))
            O[i] = p*(1-(d[i]+c/2)*r(d[i],c))
            assert O[i] >= 0
            prev.append(O[i])
        for i,j,f in moves:
            g = f*r(d[i],c)
            assert not g or y[j]-y[i] == 1
            O[i] += g
            I[j] += g
        for i,p in enumerate(w):
            z = y[i]+c
            u = (2*z+1)//2
            bands[u] = bands.get(u,0)+p
            if antichain[i]==k:
                covered += max(I[i],O[i])
                deficit += max(p-max(I[i],O[i]),0)
            if D[i] >= S/4:
                assert O[i]/p == 1-z*r(d[i],c)/2
                eta = max(eta,abs(I[i]/p-1-z*r(d[i],c)/2))
            div = I[i]-O[i]
            positive += max(div,0)
            wrong += max(div if 2*z < 1 else -div,0)
            lost += max(p-max(I[i],O[i]),0)
            if 2*z >= 1:
                cut += div
            if -1 <= 2*z < 1:
                cross += O[i]
                middle += p
    assert not any(prev) and middle == band
    assert cut == cross and positive == cross+wrong
    assert max(bands.values())<=opt and covered<=positive
    assert opt<=covered+deficit<=positive+lost and deficit<=lost
    return dict(cross=cross/sum(w), sign_cost=wrong/sum(w), all_vertex_deficit=lost/sum(w),
                optimal_antichain_cover=covered/sum(w), optimal_antichain_deficit=deficit/sum(w),
                max_scaled_eta=S*eta, exceptional_mass=Q(sum(p for p,t in zip(w,D) if t<S/4),sum(w)))


def run(names):
    w,y,moves = build(names)
    norm = sum(w)
    S = sum(p*x*x for p,x in zip(w,y))/norm
    H = height(w,moves,[1]*len(w))
    cases = []
    if len(w)<=12:
        brute = [(height(w,moves,mask),sum(p*t for p,t in zip(w,mask)))
                 for mask in product(range(2),repeat=len(w))]
    for h in range(1,H+2):
        band = sum(p for p,x in zip(w,y) if -h<=2*x<h)
        opt, chosen = optimize(w,moves,h)
        assert 0 < band <= opt <= norm
        if len(w)<=12:
            assert opt == max(v for k,v in brute if k<=h)
        if h>=H:
            assert opt == norm
        item = dict(h=h, band_units=band, optimum_units=opt, scaled_gap=S*Q(opt-band,band),
                    chosen_mask=hex(sum(v<<i for i,v in enumerate(chosen))))
        if 4*(h-1)<=S:
            item["flow"] = lifted(w,y,moves,h,opt,S,band,chosen)
        cases.append(item)
    return dict(factors=names,points=len(w),units=norm,S=S,chain_height=H,brute=len(w)<=12,
                cases=cases)


def sharp():
    # Permuting coordinates and choosing uniform leaves gives a random
    # maximal chain uniform in each rank. Hence W_h equals the sum of the
    # h largest rank masses, attained by their union.
    for k,n,h in [(k,n,h) for m in (1,3,8,20,80) for k,n,h in
                  [(4,5*m+3,1),(3,4*m+2,1),(3,4*m,2)]]:
        ranks = [comb(n,i)*k**i for i in range(n+1)]
        mu = Q(k*n,k+1)
        S = Q(n*k,(k+1)**2)
        band = sum(v for i,v in enumerate(ranks) if -h<=2*(i-mu)<h)
        opt = sum(sorted(ranks,reverse=True)[:h])
        if k==4:
            assert Q(opt,band) == Q(4*((n-3)//5+1),4*((n-3)//5)+3)
        yield dict(leaves=k,n=n,h=h,ratio=Q(opt,band),scaled_gap=S*Q(opt-band,band))


def main():
    if not __debug__:
        raise RuntimeError("Use normal Python with assertions enabled")
    instances = [["star3"]*n for n in range(1,5)]
    instances += [["isolated"]*n for n in range(1,5)]
    instances += [["bent"]*n for n in range(1,4)]
    instances += [["star4"],["weighted"],["star4","chain2"],["isolated","skew"],
                  ["star3","skew","bent"],["chain7","chain7","isolated"],
                  ["chain11","bent","weighted"],["chain11","chain7","star3"]]
    products = [run(keys) for keys in instances]
    cases = [c for p in products for c in p["cases"]]
    stats = dict(products=len(products), cases=len(cases), even=sum(c["h"]%2==0 for c in cases),
                 strict_gap=sum(c["optimum_units"]>c["band_units"] for c in cases),
                 max_scaled_gap=max(c["scaled_gap"] for c in cases),
                 flow_cases=sum("flow" in c for c in cases),
                 brute_cases=sum(len(p["cases"]) for p in products if p["brute"]))
    out = dict(summary=stats, products=products, star_sharpness=list(sharp()),
               masks="Bit i in lexicographic product order. Divide units by product units.",
               arithmetic="All rational values are exact, written as fraction strings.")
    Path(__file__).with_suffix(".json").write_text(json.dumps(out,indent=2,default=str)+"\n",
                                                 encoding="utf-8")
    print(stats)


if __name__ == "__main__":
    main()
