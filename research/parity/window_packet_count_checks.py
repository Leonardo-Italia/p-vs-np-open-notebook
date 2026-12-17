from itertools import product
from random import Random
from collections import Counter
import sys
from window_packet_count import count,weights_count

def direct(D,F):
    allowed=[(s,set(rows)) for s,rows in F]
    return sum(all(tuple(x[i] for i in s) in a for s,a in allowed) for x in product(*D))

def abstract(C):
    n=len(C);D=[[0,1] for _ in range(2*n)]+[[0,1,2,3] for _ in C]
    # Two distinct codes for trit zero. Mirror constraints do not double count.
    a=[0,1,2,0]
    F=[];A=[]
    for i,(b,m) in enumerate(C):
        u,v,w=i,(i+1)%n,(i+2)%n
        t=n+i;j=2*n+i
        s=[-1 if m&(4>>k) else 1 for k in range(3)]
        F.append(((u,v,j),[q for q in product(D[u],D[v],D[j]) if (s[0]*q[0]+s[1]*q[1]-a[q[2]])%3==0]))
        f=((j,w,t),[q for q in product(D[j],D[w],D[t]) if (a[q[0]]+s[2]*q[1]+q[2]-b+m.bit_count())%3==0])
        F.extend((f,f))
        A.append((s,a))
    return D,F

def transfer(C):
    n=len(C)
    def local(i,x,y,z):
        b,m=C[i]
        p,q,r=(v if not(m&(4>>k)) else 1-v for k,v in enumerate((x,y,z)))
        if (b-p-q-r)%3==2:return 0
        u=((x if not m&4 else -x)+(y if not m&2 else -y))%3
        return 2 if not u else 1
    total=0
    for a,b in product((0,1),repeat=2):
        layer={(a,b):1}
        for i in range(n):
            new=Counter()
            for (x,y),v in layer.items():
                for z in (0,1):new[y,z]+=v*local(i,x,y,z)
            layer=new
        total+=layer[a,b]
    return total

def main():
    from window_checks import controls,system
    rng=Random(170214)
    for _ in range(700):
        D=[list(range(rng.randrange(1,5))) for _ in range(rng.randrange(7))]
        F=[]
        for _ in range(rng.randrange(7)):
            S=rng.sample(range(len(D)),rng.randrange(min(len(D),4)+1))
            table=[x for x in product(*(D[j] for j in S)) if rng.randrange(3)]
            if table and rng.randrange(2):table.append(table[0])
            F.append((S,table))
        tail=rng.sample(range(len(D)),rng.randrange(len(D)+1))
        assert count(D,F,tail)[0]==direct(D,F)
    assert count([[0,1]]*2,[([0,1],[(0,0),(1,1)])],cap=2)==(None,4)
    print("700 direct table enumeration controls; cap refuses safely",flush=True)
    for q in (1,2,4,8,16,24):
        for yes in (True,False):
            C=controls(q,yes)
            D,F=abstract(C)
            expected=transfer(C)
            assert expected==(2**(3*q+1)+2**(q+5)-4*q-22 if yes else 0)
            got,peak=count(D,F,tuple(range(len(C))))
            assert got==expected and bool(got)==yes and peak<=32
            if q<=4:
                p=system(C,14+q)
                n=len(p)
                z=weights_count(n,((v,p[i-1]) for i,v in enumerate(p)))
                assert z[0]==expected and z[1]<=32, (yes,q,z,expected)
            print("window",q,yes,got,peak,flush=True)
    if '--physical' in sys.argv:
        from array import array
        from mod3_physical import compiled
        p=system(controls(1,True))
        n,w=compiled(p); order=array('I',(v for _,v in w))
        incoming=((order[(i+53)%n],order[(i+54)%n]) for i in range(n-1,-1,-1))
        t=weights_count(n,incoming)
        assert t[0]==transfer(controls(1,True)) and t[1]<=32
        print("physical positive",n,t,flush=True)
if __name__=="__main__":
    main()
