"""An optional second entrance through exact-one tables. No signed parser."""
from collections import defaultdict, Counter
from itertools import product
from residue import packets, need

E=[(0,0,1),(0,1,0),(1,0,0)]


def stars(triples):
    """Quotient forced equal or complementary bits and project disjoint stars."""
    parent={-1:(-1,0)}
    def find(x):
        path=[]
        while True:
            y,p=parent.setdefault(x,(x,0))
            if x==y:
                break
            path.append((x,p))
            x=y
        parity=0
        for i,p in reversed(path):
            parity^=p
            parent[i]=(x,parity)
        return x,parity
    def impose(x,y,d):
        a,p=find(x)
        b,q=find(y)
        if a==b:
            need(p^q==d,"inconsistent alias")
            return False
        parent[max(a,b)]=(min(a,b),p^q^d)
        return True
    thirds={}
    for row in triples:
        need(len(set(row))==3)
        for i,x in enumerate(row):
            pair=tuple(sorted((row[i-2],row[i-1])))
            impose(x,thirds.setdefault(pair,x),0)
    del thirds
    while True:
        changed=False
        kept=set()
        for row in triples:
            args=tuple(sorted(find(v) for v in row))
            s=sorted({v for v,_ in args if v!=-1})
            if len(s)==3:
                kept.add(args)
                continue
            rows=[]
            for r in product(range(2),repeat=len(s)):
                a=dict(zip(s,r))
                a[-1]=0
                if sum(a[x]^b for x,b in args)==1:
                    rows.append(r)
            need(rows,"empty exact-one quotient")
            if len(rows)==1:
                for x,t in zip(s,rows[0]):
                    changed |= impose(x,-1,t)
            elif len(rows)<2**len(s):
                need(len(rows)==2 and len(s)==2)
                if rows[0][0]==rows[1][0]:
                    changed |= impose(s[0],-1,rows[0][0])
                elif rows[0][1]==rows[1][1]:
                    changed |= impose(s[1],-1,rows[0][1])
                else:
                    changed |= impose(s[0],s[1],rows[0][0]^rows[0][1])
        if not changed:
            break
    freq=Counter(v for r in kept for v,_ in r)
    centers=[]
    edges=[]
    for r in sorted(kept):
        alive=[(v,b) for v,b in r if freq[v]>1]
        if len(alive)==3:
            centers.append(r)
        elif len(alive)==2:
            edges.append(alive)  # the projected pair forbids two true literals
        else:
            need(False,"not a star")
    middle={v for c in centers for v,b in c}
    need(len(middle)==3*len(centers))
    attached=defaultdict(list)
    for a,b in edges:
        if b[0] in middle:
            a,b=b,a
        need(a[0] in middle and b[0] not in middle)
        attached[a[0]].append((a[1],b))
    relations=[]
    for center in centers:
        scope=sorted({w for v,_ in center for _,(w,_) in attached[v]})
        need(len(scope)<=3)
        out=[]
        for row in product(range(2),repeat=len(scope)):
            states=dict(zip(scope,row))
            for r in E:
                z={x:t^b for (x,b),t in zip(center,r)}
                if all((z[v]^p)+(states[w]^q)<=1 for v,_ in center
                       for p,(w,q) in attached[v]):
                    out.append(row)
                    break
        relations.append((scope,out))
    return relations


def combine(tables):
    """Intersect equal scopes before the packet construction."""
    merged={}
    for scope,rows in tables:
        key=tuple(scope)
        if key in merged:
            merged[key].intersection_update(rows)
        else:
            merged[key]=set(rows)
    return [(list(s),sorted(r)) for s,r in sorted(merged.items())]


def identify(gs,dom,factors):
    """Collapse disjoint binary bijections, keeping representatives as states."""
    parent={}
    for (ids,rows) in factors:
        if len(ids)!=2:
            continue
        x,y=ids
        if len(dom[x])==len(dom[y])==len(rows) and x not in parent and y not in parent:
            # Domains already arc-consistent.
            parent[y]=(x,{b:a for a,b in rows})
            parent[x]=(x,{t:t for t in dom[x]})
    out=[i for i in range(len(gs)) if i not in parent or i==parent[i][0]]
    where={x:j for j,x in enumerate(out)}
    result=[]
    for ids,rows in factors:
        group=[parent[i][0] if i in parent else i for i in ids]
        names=sorted(set(group))
        used=set()
        for row in rows:
            image=[parent[i][1][t] if i in parent else t for i,t in zip(ids,row)]
            d=dict(zip(group,image))
            if all(d[v]==t for v,t in zip(group,image)):
                used.add(tuple(d[v] for v in names))
        if len(names)==1 and len(used)==len(dom[names[0]]):
            continue
        result.append(([where[i] for i in names],sorted(used)))
    return [gs[i] for i in out],[dom[i] for i in out],result


def entrance(triples,n):
    from residue_weights import clusters
    gs,dom,f=packets(combine(clusters(stars(triples),n)))
    while True:
        if any(not d for d in dom) or any(not r for _,r in f):
            return [],[],[([],[])]
        old=len(gs)
        gs,dom,f=identify(gs,dom,f)
        if len(gs)==old:
            return gs,dom,f
        # Restore arc consistency in the merged domains.
        while True:
            changed=False
            for i,(ids,rows) in enumerate(f):
                kept=[r for r in rows if all(x in dom[j] for x,j in zip(r,ids))]
                f[i]=(ids,kept)
                for k,j in enumerate(ids):
                    d=sorted({r[k] for r in kept})
                    if d!=dom[j]:
                        dom[j]=d
                        changed=True
            if not changed:
                break
