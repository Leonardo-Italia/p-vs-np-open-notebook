"""Note 18. Recover a mod-three contradiction from unlabeled cubic triples.

discover() looks for a proof. verify() uses only occurrence equality, Boolean
propagation on triples and summation. Variable and clause names may be permuted.
"""
from collections import Counter, defaultdict
from itertools import combinations, product


class Unknown(ValueError):
    """No certificate from this parser."""


def need(condition, text="unrecognized structure"):
    if not condition:
        raise Unknown(text)


def quotient(rows):
    """Only the implication E(a,b,u) & E(a,b,v) -> u=v is used."""
    n = len(rows)
    parent = list(range(n))

    def root(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    index = {}
    outer = set()
    for row in rows:
        need(len(row) == len(set(row)) == 3)
        need(all(type(x) is int and 0 <= x < n for x in row))
        a,b,c = sorted(row)
        for pair,t in (((a,b),c),((a,c),b),((b,c),a)):
            prev = index.setdefault(pair,t)
            if prev != t:
                outer.update((prev,t))
                i,j = sorted((root(prev),root(t)))
                parent[j] = i
    return [tuple(root(v) for v in row) for row in rows],outer


def signed(rows):
    """Return signed literals as (representative, required bit) pairs."""
    q,outer = quotient(rows)
    retained = [r for orig,r in zip(rows,q) if sum(v in outer for v in orig) >= 2]
    pins = [r for r in retained if len(set(r)) != 3]
    need(len(pins) == 1 and len(set(pins[0])) == 2)
    zero = next(x for x in pins[0] if pins[0].count(x) == 2)
    other = {}
    for r in retained:
        if r != pins[0] and zero in r:
            a,b = (x for x in r if x != zero)
            need(a not in other and b not in other)
            other[a],other[b] = b,a

    choices = []
    uses = defaultdict(list)
    for r in retained:
        if zero in r:
            continue
        tagged = [x for x in r if x in other]
        if not tagged:
            choices.append(r)
        else:
            need(len(tagged) == 1)
            for x in r:
                if x not in other:
                    uses[x].append(tagged[0])

    result = []
    for row in choices:
        sequence = sorted(row,key=lambda x:len(uses[x]))
        literals = []
        for i,x in enumerate(sequence):
            rest = uses[x].copy()
            need(len(rest) == i+1)
            for prev in literals:
                need(prev in rest)
                rest.remove(prev)
            literals.append(other[rest[0]])
        # Repeating a literal in a padded clause does not change its truth.
        clause = frozenset((min(v,other[v]),int(v<other[v])) for v in literals)
        result.append(clause)
    return result


def project(clauses):
    """Eliminate the initial one-positive/one-negative variables, once."""
    occ = defaultdict(list)
    for i,row in enumerate(clauses):
        for v,b in row:
            occ[v].append((i,b))
    links = {v for v,lst in occ.items() if len(lst) == 2 and
             lst[0][1] != lst[1][1] and lst[0][0] != lst[1][0] and
             all(len(clauses[i]) == 3 for i,_ in lst)}
    graph = [[] for _ in clauses]
    for v in links:
        (i,_),(j,_) = occ[v]
        graph[i].append(j)
        graph[j].append(i)
    seen = set()
    projected = []
    for i in range(len(graph)):
        if i in seen:
            continue
        frontier = [i]
        seen.add(i)
        terms = set()
        nodes = degree = 0
        while frontier:
            j = frontier.pop()
            nodes += 1
            degree += len(graph[j])
            terms.update((v,b) for v,b in clauses[j] if v not in links)
            for h in graph[j]:
                if h not in seen:
                    seen.add(h)
                    frontier.append(h)
        need(degree == 2*(nodes-1), "non-tree auxiliary component")
        if len({v for v,b in terms}) == len(terms):
            projected.append(tuple(sorted(terms)))
    return projected


def masks(vars_,clauses):
    pos = {v:i for i,v in enumerate(vars_)}
    for row in clauses:
        support = sum(1<<pos[v] for v,_ in row)
        bad = sum((1-b)<<pos[v] for v,b in row)
        yield support,bad


def consequences(scope,clauses):
    """Compute the annihilator of the augmented satisfying points over F3."""
    m = len(scope)
    tests = list(masks(scope,clauses))
    pivot = {}
    for u in range(1<<m):
        if any(u & mask == bad for mask,bad in tests):
            continue
        w = [(u>>i)&1 for i in range(m)]+[1]
        for i in range(m+1):
            if not w[i]:
                continue
            if i in pivot:
                w = [(x-w[i]*y)%3 for x,y in zip(w,pivot[i])]
            else:
                pivot[i] = [x*w[i]%3 for x in w]
                break
        if len(pivot) == m+1:
            return
    for free in range(m+1):
        if free in pivot:
            continue
        w = [0]*(m+1)
        w[free] = 1
        for i in sorted(pivot,reverse=True):
            w[i] = -sum(x*y for x,y in zip(w,pivot[i]))%3
        yield (scope,w[:-1],(-w[-1])%3)


def width_ok(n,w):
    # Avoid an exponential search on a spurious scope outside the image.
    return w <= (64*(n+1)**2).bit_length()-1


def one_hot_subtables(scope,group):
    # Degree-one charges share their scope with the domain predicate.
    # Try all relabelings of "exactly one" contained among the clauses.
    clauses = set(group)
    for center in product(range(2),repeat=3):
        domain = [tuple(zip(scope,bits)) for bits in product(range(2),repeat=3)
                  if sum(x==y for x,y in zip(bits,center)) != 1]
        if all(row in clauses for row in domain):
            yield domain


def equations(rows):
    scopes = defaultdict(list)
    for row in project(signed(rows)):
        scopes[tuple(v for v,b in row)].append(row)
    for scope,local in sorted(scopes.items()):
        need(width_ok(len(rows),len(scope)), "scope exceeds polynomial budget")
        # Include the one-hot domain conditions and shorter redundant clauses.
        extra = [row for k in range(min(len(scope),4))
                 for small in combinations(scope,k) for row in scopes.get(small,())]
        # Prefer a nonempty relaxation over an empty joint six-bit table.
        if len(scope) == 6:
            sub = [t for t in combinations(scope,3) if t in scopes]
            if (len(sub)==2 and set(sub[0]).isdisjoint(sub[1]) and
                    any(len(scopes[t])>5 for t in sub)):
                for a,b in product(*(one_hot_subtables(t,scopes[t]) for t in sub)):
                    weak = list(consequences(scope,local+a+b))
                    if not any(not any(c) and d for _,c,d in weak):
                        yield from weak
        yield from consequences(scope,local+extra)


def add_scaled(dst,src,c):
    for v,b in src.items():
        a = (dst.get(v,0)+c*b)%3
        if a:
            dst[v] = a
        else:
            dst.pop(v,None)


def discover(rows):
    """Return JSON-compatible terms [multiplier, scope, coefficients, rhs]."""
    basis = {}
    source = []
    for scope,coef,rhs in equations(rows):
        row = {v:a for v,a in zip(scope,coef) if a}
        if rhs:
            row[-1] = rhs
        proof = {len(source):1}
        source.append((scope,coef,rhs))
        while row:
            v = max(row)
            if v in basis:
                e,h = basis[v]
                c = -row[v]
                add_scaled(row,e,c)
                add_scaled(proof,h,c)
                continue
            inv = row[v]
            if v == -1:
                return [[b*inv%3,list(source[i][0]),source[i][1],source[i][2]]
                        for i,b in sorted(proof.items())]
            basis[v] = ({j:b*inv%3 for j,b in row.items()},
                        {j:b*inv%3 for j,b in proof.items()})
            break
    return None


def propagator(rows):
    """Contradiction by exact-one unit propagation on the equality quotient."""
    from collections import deque
    q,outer = quotient(rows)
    where = defaultdict(list)
    forced = set()
    for orig,r in zip(rows,q):
        # Dropping any constraints here remains sound. This filter is for speed.
        if sum(v in outer for v in orig) < 2:
            continue
        for i,v in enumerate(r):
            a,b = r[i-2],r[i-1]
            where[v].append((a,b))
            if a == v or b == v:
                forced.add(v)

    def conflicts(scope,bad):
        # Bit i of a word stands for local assignment i.
        size = 1<<len(scope)
        remaining = bad
        facts = defaultdict(lambda:[0,0])
        queue = deque()
        def push(v,b,w):
            nonlocal remaining
            w &= remaining
            if w:
                f = facts[v]
                w &= ~f[b]
                if w:
                    f[b] |= w
                    remaining &= ~(w & f[1-b])
                    queue.append((v,b,w))
        for j,v in enumerate(scope):
            step = 1<<j
            # Alternate runs of step zeroes and step ones.
            stripe = ((1<<size)-1)//((1<<step)+1)
            push(v,0,stripe)
            push(v,1,stripe<<step)
        for v in forced:
            push(v,0,bad)
        while remaining and queue:
            v,b,w = queue.popleft()
            w &= remaining
            if not w:
                continue
            for u,t in where[v]:
                if b:
                    push(u,0,w)
                    push(t,0,w)
                else:
                    push(u,1,w & facts[t][0])
                    push(t,1,w & facts[u][0])
        return not remaining

    return conflicts,set(where)


def verify(rows,proof):
    """No signed reconstruction, chain decoding, or affine search here."""
    try:
        if not isinstance(proof,list) or not 1 <= len(proof) <= len(rows)+1:
            return False
        conflicts,names = propagator(rows)
        lhs = Counter()
        tests = Counter()
        total = 0
        for scale,scope,a,b in proof:
            if not isinstance(scope,list) or not isinstance(a,list):
                return False
            if type(scale) is not int or scale not in (1,2):
                return False
            if not width_ok(len(rows),len(scope)) or len(scope) != len(a):
                return False
            if any(type(x) is not int or x not in names for x in scope):
                return False
            if len(set(scope)) != len(scope):
                return False
            if any(type(x) is not int or not 0 <= x < 3 for x in a+[b]):
                return False
            for mask in range(1<<len(scope)):
                val = sum(c for i,c in enumerate(a) if mask>>i & 1)
                if (val-b)%3:
                    tests[tuple(scope)] |= 1<<mask
            total += scale*b
            for v,c in zip(scope,a):
                lhs[v] += scale*c
        return (total%3 == 1 and all(t%3 == 0 for t in lhs.values()) and
                all(conflicts(scope,bad) for scope,bad in tests.items()))
    except (TypeError,ValueError,IndexError,KeyError):
        return False


def refute(rows):
    try:
        proof = discover(rows)
        return proof if verify(rows,proof) else None
    except Unknown:
        return None
