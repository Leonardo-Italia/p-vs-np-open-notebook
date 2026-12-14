"""Independent tests of the decision algorithms and minimality claim.
Run with assertions enabled. No dependency outside the Python standard library.
"""
from collections import Counter, defaultdict
from itertools import permutations, product
from random import Random
from frontier import (balanced, comb_tree, decide, interfaces, numerical, numerical_capacity, optimum,
                      regions, Boundary)

if not __debug__:
    raise RuntimeError("enable assertions")


def order(A,B):
    def expand(P):
        return tuple(j for i in P for j in (2*i-1,2*i))
    return (0,)+expand(A)+(2*(len(A)+len(B))+1,)+expand(B)[::-1]


def edges(p):
    return list(zip(p,p[1:]+p[:1]))


def chords(p):
    pos = {v:j for j,v in enumerate(p)}
    return [sorted((pos[i],pos[i+1])) for i in range(0,len(p),2)]


def crossing(p):
    C = chords(p)
    G = [set() for _ in C]
    for i,(a,b) in enumerate(C):
        for j,(c,d) in enumerate(C):
            if a<c<b<d:
                G[i].add(j)
                G[j].add(i)
    return G


def legal(A,B):
    p = order(A,B)
    n = len(p)
    if any(x == y-1 for P in (A,B) for x,y in zip((0,)+P,P+(n//2,))):
        return False
    G = crossing(p)
    col = {}
    for v in range(len(G)):
        if v not in col:
            col[v] = 0
            stack = [v]
            while stack:
                i = stack.pop()
                for j in G[i]:
                    if j not in col:
                        col[j] = 1-col[i]
                        stack.append(j)
                    if col[i] == col[j]:
                        return False
    assert sorted(p) == list(range(n)) and all((x-y)%2 for x,y in edges(p))
    assert {min(x,y) for x,y in edges(p) if abs(x-y)==1} == set(range(1,n-1,2))
    weights = {(1<<x)+(1<<y) for x,y in edges(p)}
    assert len(weights) == n and max(weights) < 2*((1<<n)-1)//3
    return True


def subsets(p):
    """Integer meet-in-the-middle, no carries or pair constraints."""
    n = len(p)
    target = 2*((1<<n)-1)//3
    W = [(1<<x)+(1<<y) for x,y in edges(p)]
    def sums(U):
        s = [0]
        for w in U:
            s += [x+w for x in s]
        return s
    low = defaultdict(list)
    for mask,value in enumerate(sums(W[:n//2])):
        low[value].append(mask)
    for j,x in enumerate(sums(W[n//2:])):
        for i in low.get(target-x,()):
            yield i+(j << (n//2))


def cut_words(p,masks,k):
    """Actual crossing edge bits and the carry computed from lower endpoints."""
    boundary = 2*k+1
    ed = edges(p)
    cut = [i for i,(x,y) in enumerate(ed) if (x<boundary)!=(y<boundary)]
    S = set()
    for mask in masks:
        lower = sum(1<<v for i,e in enumerate(ed) if mask>>i & 1 for v in e if v<boundary)
        S.add(tuple((mask>>i)&1 for i in cut)+(lower >> boundary,))
    return len(cut)+1,S


def check_groups(A,B,rng):
    m,E = interfaces(A,B)
    colors = [rng.randrange(3) for _ in range(m+1)]
    cut = Boundary(E,colors)
    # Enumerate raw assignments satisfying only the sender inequality.
    # Group by the receiving vertex and source region, without normalizing bits.
    raw = set()
    def decode(a):
        totals = Counter()
        for i,b in zip(cut.ids,a):
            x,y,t = E[i]
            totals[y,colors[x]] += b
        return tuple(sorted(totals.items()))
    for a in product(range(2),repeat=len(cut.ids)):
        send = {}
        for i,b in zip(cut.ids,a):
            x,y,t = E[i]
            send.setdefault(x,{})[t] = b
        if all(d.get(0,0) <= d.get(1,1) for d in send.values()):
            raw.add(decode(a))
    reps = [decode([(w>>i & 1)^E[i][2] for i in cut.ids]) for w in cut.words()]
    assert set(reps) == raw and len(raw) == len(reps) == cut.capacity


def check_relaxation(A, B, k):
    # Use full carry sequences instead of a subset automaton.
    m = len(A)+len(B)
    crossing = [(v,t) for p in (A,B) for v,t in zip(p,p[1:]) if (v<=k)!=(t<=k)]
    def side(lo,hi):
        words = set()
        for seq in product((0,1),repeat=hi-lo+2):
            c = dict(enumerate(seq,lo-1))
            a = {i:int(c[i]==c[i-1]) for i in range(lo,hi+1)}
            b = {i:(1-c[i-1])*c[i] for i in range(lo,hi+1)}
            words.add((c[k],)+tuple(b[v] if v in b else a[t] for v,t in crossing))
        return len(words)
    assert numerical_capacity(A,B,k) == (len(crossing), side(1,k), side(k+1,m))


def small():
    rng = Random(431)
    first = None
    total = 0
    for m in range(2,9):
        count = yes = 0
        for p in permutations(range(1,m+1)):
            for j in range(m+1):
                a,b = p[:j],p[j:]
                if a > b or not legal(a,b):
                    continue
                seq = order(a,b)
                masks = list(subsets(seq))
                found = bool(masks)
                shuffled = rng.sample(p,m)
                for tree in (balanced(p),balanced(shuffled),comb_tree(shuffled)):
                    assert decide(a,b,tree) == found
                assert numerical(a,b) == found
                val, tree = optimum(a,b,shuffled)
                assert decide(a,b,tree,statistics=True)[:2] == (found,val)
                check_groups(a,b,rng)
                for k in range(m+1):
                    check_relaxation(a,b,k)
                for k in range(1,m):
                    w,S = cut_words(seq,masks,k)
                    assert len(S) <= (2**w+1)//3
                    if w == 3 and len(S)==3 and first is None:
                        first = (m,a,b,k,S)
                count += 1
                yes += found
        total += count
        print(f"N={2*m+2}: {count} layouts, {yes} yes")
    assert first[0] == 8
    a,b = (2,4),(3,5,1,8,7,6)
    p = order(a,b)
    assert cut_words(p,list(subsets(p)),5) == (3,{(0,1,0),(0,0,1),(1,0,0)})
    print("minimum strict interior saturation: N=18, tested layouts",total)


def dense(h):
    m = 3*h+8
    return tuple([3,2,1]+[v for i in range(h) for v in [m-2*i,m-2*i-1,4+i]]
                 +list(range(h+8,h+3,-1)))


def nontrivial():
    rng = Random(1429)
    for a,b,target in [((5,4,3,2,1,6,8),(7,9,14,13,12,11,10),6),
                       ((5,4,3,2,1,6,8),(9,7,14,13,12,11,10),2),
                       ((5,8),(3,2,1,4,6,9,7,14,13,12,11,10),0),
                       ((5,8),(3,2,1,6,4,7,9,14,13,12,11,10),0),
                       ((5,8),(3,2,1,6,4,9,7,14,13,12,11,10),0)]:
        assert legal(a,b)
        assert len(list(subsets(order(a,b)))) == target
        assert numerical(a,b) == (target != 0)
        for _ in range(5):
            tree = balanced(rng.sample(a+b,len(a+b)))
            assert decide(a,b,tree) == (target != 0)
    print("30 columns: three negative and two positive controls")
    # H Z and D0 Z from Note 12, with the pair lists shifted to one-based.
    for A,B,target in [((2,4),(5,8,7,6,1,9,3),0),((3,5,7),(6,8,1,9,2,4),2)]:
        a,b = A+(12,11,10,13), B+(14,17,16,15)
        assert legal(a,b)
        assert len(list(subsets(order(a,b)))) == target
        assert numerical(a,b) == decide(a,b,balanced(range(1,18))) == (target != 0)
    print("36 columns: independently verified NO and YES")

def families():
    for h in range(1,81):
        a = dense(h)
        assert legal(a,())
        m = len(a)
        G = crossing(order(a,()))
        expected = [set() for _ in G]
        def add(i,j):
            expected[i].add(j)
            expected[j].add(i)
        for i in (0,1,2,*range(h+3,m)):
            add(i,i+1)
        add(0,3)
        add(h+3,h+8)
        add(3,m)
        add(3,m-2)
        for j in range(1,h):
            add(3+j,m-2*j)
            add(3+j,m-2*j-2)
        assert G == expected
        w,left,right = numerical_capacity(a,(),h+3)
        assert w == 2*h+1 and left <= 2**(h+3)
        if h <= 12:
            yes,peak,raw,live = numerical(a,(),statistics=True)
            assert yes and peak <= 2**(h+5)
            if h in (1,5,10,12):
                print(f"dense h={h}: raw {1<<raw}, certified {peak}, live {live}")
    for r in range(1,31):
        a = tuple(6*i+j for i in range(r) for j in (5,4,3,2,1,6) if 6*i+j < 6*r)
        assert legal(a,())
        m,E = interfaces(a,())
        cut = regions(E,m,set(range(1,m+1,2)))
        assert len(cut.ids) == 12*r-4
        assert cut.capacity == 64 * 18**(2*r-2)
    print("dense family h=1..80, split blocks r=1..30")


if __name__ == "__main__":
    small()
    nontrivial()
    families()
