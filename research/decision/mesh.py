"""Check the crossings giving the bank mesh, using exact heights."""
from fractions import Fraction
from itertools import product

from lift import half


def certificate(k, x, y, z, fixed):
    paths, _, _ = half(True, x, y, z, fixed)
    pos = {v: i+1 for i, v in enumerate(v for row in paths for v in row)}
    n = len(pos)
    scale = 4*n**3+1

    def pt(v):
        return pos[v], scale*v+pos[v]**2

    t = k//3
    q = 2*(k-1)//3
    tails = [v for i in range(1, t+1) for v in (paths[i][0], paths[i][-1])]
    gaps = [min(paths[j][:6]) for j in range(t+1, k)]
    assert q == min(len(tails), len(gaps))
    assert len(set(tails)) == len(tails) and len(set(gaps)) == len(gaps)
    for h in gaps:
        assert h-1 in paths[0]
        a, b = pt(h-1), pt(h)
        params = set()
        for v in tails:
            x0, y0 = pt(v)
            f = Fraction(x0-a[0], b[0]-a[0])
            assert 0 < f < 1 and a[1]+f*(b[1]-a[1]) > y0
            assert f not in params
            params.add(f)
    return len(tails)*len(gaps)


def main():
    checks = count = 0
    for k in range(3, 41):
        x = tuple(i%2 for i in range(k))
        y = tuple((i+1)%2 for i in range(k))
        for a,b,z in [(x,x,0),(y,y,0),((1,)+x[1:],(0,)+x[1:],1)]:
            for fixed in (False, True):
                checks += certificate(k,a,b,z,fixed)
                count += 1
    print(f'{checks} distinct expected contacts across {count} free or pinned bank layouts')

    # Check the elementary 2/3-balance bound in the up-to-one-hit-per-rail
    # relaxation, for every small set of hit-row and hit-column labels.
    for q in range(2, 9):
        for r,c in product(range(q+1), repeat=2):
            s = max(r,c)
            if 3*s < q:
                assert q-c > 0 and 3*(q-r)*q > 2*q*q
    print('weighted balance arithmetic checked for q=2..8')


if __name__ == '__main__':
    main()
