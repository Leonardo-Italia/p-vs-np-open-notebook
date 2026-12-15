"""Check register reordering with the fixed disk seam (requires NetworkX)."""
from itertools import permutations, product
import sys
from lift import half, construct
from sharp import route, words

def columns(m):
    return tuple(i*m+j for j in range(m)
                 for i in (range(m) if j%2==0 else reversed(range(m))))

def main():
    checks = 0
    for k in range(1,5):
        for order in permutations(range(k)):
            for x,y,z in product(product(range(2),repeat=k),
                                 product(range(2),repeat=k),range(2)):
                for side in (False,True):
                    xx = tuple(x[i] for i in order)
                    yy = tuple(y[i] for i in order)
                    residue = ((sum(x)-sum(y)-z) if side else
                               (sum(y)-sum(x)-z)) % 3
                    assert (route(side,xx,yy,z) is not None) == (residue == 0)
                    checks += 1
    print('Route/residue checks:',checks,flush=True)
    placements = 0
    for k in range(1,5):
        for order in permutations(range(k)):
            candidates = list(words(k))
            for z0 in (0,1):
                x,y,z = next(v for v in reversed(candidates) if v[2]==z0)
                for side in (True,False):
                    args = (x,y) if side else (y,x[1:]+x[:1])
                    for fixed in (False,True):
                        half(side,*args,z,fixed,order)
                        placements+=1
    print('Concrete placements:',placements,flush=True)
    for m in range(2,81):
        k=m*m
        order=columns(m)
        assert sorted(order)==list(range(k))
        es={tuple(sorted(edge)) for edge in zip(order,order[1:])}
        assert all((i*m+j,(i+1)*m+j) in es
                   for i in range(m-1) for j in range(m))
        d=[0]*(k+1)
        for a,b in es:
            d[a]+=1;d[b]-=1
        w=s=0
        for n in d:
            s+=n;w=max(s,w)
        assert s==0 and w<=m
    print('79 column-snake grid and scan checks',flush=True)
    if '--full' in sys.argv:
        for k,order in ((2,(1,0)),(4,columns(2))):
            x = (1,)+(0,)*(k-1); y = (0,)*k
            r=construct(x,y,1,False,k==4,right_order=order)
            print('Full compiled lift:',r,flush=True)

if __name__=='__main__':
    main()
