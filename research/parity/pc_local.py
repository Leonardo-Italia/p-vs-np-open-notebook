"""Finite bridge checks; the asymptotic PC argument is in Note 16."""
from itertools import product
from check import PIN, SWAP, CROSS, SMALL, LARGE, table

ROOTS=(1,2,3)  # 2=w, 3=w+1=w^2, 0b111 is w^2+w+1
def mul(x,y):
    z=0
    while y:
        if y&1:z^=x
        x<<=1
        if x&4:x^=7
        y>>=1
    return z
def power(x,j):
    val=1
    for _ in range(j):val=mul(val,x)
    return val
def ev(cs,x):
    val=0
    for c in reversed(cs):val=mul(val,x)^c
    return val
def delta(j,x):
    return ev((1,ROOTS[-j%3],ROOTS[-2*j%3]),x)
def monomial(x):
    z=1
    for a in x:z=mul(z,a)
    return z

def pcs():
    assert [[delta(j,x) for x in ROOTS] for j in range(3)]==[
        [1,0,0],[0,1,0],[0,0,1]]
    checks=0
    for arity in range(1,6):
        dom=tuple(product(ROOTS,repeat=arity))
        # Verify the term-wise ideal writing for every rejected tuple,
        # for each charge. The tests compare functions on the domain;
        # reduction modulo the monic domain equations is proved in the note.
        for w in ROOTS:
            for a in dom:
                value=monomial(a)^w
                if not value:continue
                inv=power(value,2)
                for x in dom:
                    q=monomial(delta(ROOTS.index(v),t) for v,t in zip(a,x))
                    assert mul(mul(q,inv),monomial(x)^w)==q
                    checks+=1
    return checks

def arithmetic(paths, phase, key, mask):
    c,d,*bits=key
    terms=[0]*sum(map(len,paths));h=0
    for j,path in enumerate(paths):
        terms[path[0]]+=bits[2*j];terms[path[-1]]+=bits[2*j+1]
        for x,y in zip(path,path[1:]):
            b=mask>>h&1;h+=1;terms[x]+=b;terms[y]+=b
    for i,z in enumerate(terms):
        expected=phase^(i%2)
        assert (z+c)%2==expected
        c=(z+c)//2
        assert c in (0,1)
    assert c==d

def port_check():
    bits=range(2)
    kinds=[((PIN,),0,{(0,0,b,b) for b in bits}),
           (SWAP,0,{(0,0,a,b,b,a) for a,b in product(bits,repeat=2)})]
    for phase in bits:
        for path in (CROSS,CROSS[::-1]):
            kinds.append(((path,),phase,{(c,c,b,b) for b,c in product(bits,repeat=2)}))
    for path in (SMALL,LARGE):
        for t in bits:
            kinds.append(((path,),1,
              {(c^(1-t),d^t,a^(1-t),b^t) for c,d,a,b in product(bits,repeat=4)
               if c+a+b==t+2*d}))
    count=0
    for paths,phase,want in kinds:
        z=table(paths,phase)
        assert set(z)==want
        for key,(mask,) in z.items():
            arithmetic(paths,phase,key,mask);count+=1
    return count

def cnf_chain(clause):
    """The auxiliary is true iff the processed signed prefix is all false."""
    n=len(clause)
    if n<=3:return [tuple(clause)]
    out=[(clause[0],clause[1],n+1)]
    for j in range(2,n-2):
        out.append((-(n+j-1),clause[j],n+j))
    out.append((-(2*n-3),clause[-2],clause[-1]))
    return out

def chain_check():
    ans=0
    for n in range(1,11):
        # Exhaust all literal truth vectors for two polarity patterns.
        for clause in [list(range(1,n+1)),[i*(-1 if i%2 else 1) for i in range(1,n+1)]]:
            rows=cnf_chain(clause)
            for vec in product(range(2),repeat=n):
                def holds(l):return vec[abs(l)-1]==int(l>0)
                val={i+1:v for i,v in enumerate(vec)}
                for j in range(1,n-2):
                    val[n+j]=int(not any(holds(l) for l in clause[:j+1]))
                def lit(l):return val[abs(l)]==int(l>0)
                assert all(any(lit(l) for l in row) for row in rows)==any(map(holds,clause))
                ans+=1
    return ans

if __name__=="__main__":
    if not __debug__:raise RuntimeError("assertions are required")
    print("F4 local ideal identities:",pcs())
    print("Carry/selector boundary rows replayed:",port_check())
    print("CNF splitting evaluations:",chain_check())
