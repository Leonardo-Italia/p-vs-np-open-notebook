"""Finite checks for the slot translations, multipliers and decoders of Note 35."""

from itertools import product


def degree_and_top(table, n):
    # Extract the ANF using subset sums of point values.
    a = [(table >> i) & 1 for i in range(1 << n)]
    for bit in (1 << i for i in range(n)):
        for mask in range(len(a)):
            if mask & bit:
                a[mask] ^= a[mask ^ bit]
    return max(((i.bit_count(), i) for i in range(len(a)) if a[i]), default=(-1, 0))


def translated():
    # A two-site address with two coarse bits. Test all active subsets.
    # An inactive site is fixed to a background word. The active functions
    # read shared inputs, and the second one is nonlinear.
    cube = range(16)
    top = [degree_and_top(g, 4) for g in range(1 << 16)]
    partitions = {i: {} for i in cube}
    for i, t in product(cube, repeat=2):
        partitions[i].setdefault(t & ~i, []).append(t)
    checks = tight = 0
    for use in range(4):
        h = []
        for u, v in product(range(2), repeat=2):
            first = (2*u+v) if use & 1 else 2
            second = (2*(u ^ v)+u*v) if use & 2 else 1
            h.append(first+4*second)
        # Pack four output values into one nibble for each offset.
        cols = [[sum((1 << j) for j in range(4) if (h[j] ^ r) == i)
                 for r in cube] for i in cube]
        values = [None]*(1 << 16)
        values[0] = [0]*16
        for g in range(1, 1 << 16):
            i = g.bit_length()-1
            v = [a ^ b for a, b in zip(values[g ^ (1 << i)], cols[i])]
            values[g] = v
            w, j = top[g]
            for group in partitions[j].values():
                total = 0
                for r in group:
                    total ^= v[r]
                assert total == 15
            # A toy linear subspace excluding 1, killed by the sum of
            # evaluations at the first three inputs. This tests separation
            # from a subspace, without using any ideal property.
            survive = sum((x & 7).bit_count() & 1 for x in v)
            assert survive*(1 << w) >= 16
            tight += int(survive*(1 << w) == 16)
            checks += 1
    print(f"{checks} translation tests, {tight} attaining the bound")


def annihilators():
    # Three variables, D=3. Consequences are functions zero on a sample
    # set. Use every possible nonempty sample and every nonzero G.
    degrees = [max(0, degree_and_top(g, 3)[0]) for g in range(256)]
    low = [[p for p in range(256) if degrees[p] <= d] for d in range(4)]
    spaces = failures = products = 0
    for sample in range(1, 256):
        for g in range(1, 256):
            if not sample & g:
                continue
            budget = 3-degrees[g]
            space = {p for p in low[budget] if not p & g & sample}
            assert 255 not in space
            for p in space:
                if degrees[p] < budget:
                    for variable in (0xaa, 0xcc, 0xf0):
                        assert p & variable in space
                        products += 1
            # Every outside choice survives after multiplication by G.
            for f in low[budget]:
                if f not in space:
                    assert sample & f & g
                elif sample & f:
                    failures += 1
            spaces += 1
    assert failures
    print(f"{spaces} multiplier spaces, {products} closure checks, "
          f"{failures} lost products with independently surviving factors")


def inconsistent_example():
    # Degree 2 over F2 on a,b,c. The equations ab=0, ac=bc=1
    # are inconsistent. Their distinct quadratic parts prevent any
    # nonzero combination of degree <2, so the degree-2 consequences
    # on the Boolean cube are exactly their span.
    a, b, c = 0xaa, 0xcc, 0xf0
    equations = [a & b, 255 ^ (a & c), 255 ^ (b & c)]
    assert equations[0] | equations[1] | equations[2] == 255
    space = {0}
    for equation in equations:
        space |= {v ^ equation for v in space}
    assert len(space) == 8
    assert all(degree_and_top(v, 3)[0] == 2 for v in space if v)

    # Fourth variable z is free. Check membership at both values.
    def passes(v):
        return v & 255 in space and v >> 8 in space

    linear = {0}
    for x in (65535, a*257, b*257, c*257, 0xff00):
        linear |= {f ^ x for f in linear}
    absolute = relative = 0
    for g in linear - {0, 65535}:
        ideal = {f for f in linear if passes(g & f)}
        assert 65535 not in ideal
        assert all((f ^ h) in ideal for f in ideal for h in ideal)
        assert not passes(g)
        for f in linear:
            if not g & f:
                absolute += 1
            elif f in ideal:
                relative += 1
    assert relative > 0
    print(f"30 affine multipliers on inconsistent equations, {absolute} zero "
          f"products, {relative} further products in the consequence space")


# F4 with w represented by 2.
MUL = ((0, 0, 0, 0), (0, 1, 2, 3), (0, 2, 3, 1), (0, 3, 1, 2))


def phase(a):
    return MUL[3][2 ^ a]


def read(data, addr):
    result = 1
    flags = []
    for slot, raw in enumerate(data):
        flag = (1 ^ (addr & 1) ^ (slot & 1)) * (1 ^ (addr >> 1) ^ (slot >> 1))
        assert flag == int(slot == addr)
        flags.append(flag)
        decoder = 2 ^ flag ^ raw
        for value in (MUL[3][decoder], phase(flag), phase(flag), phase(raw), phase(raw)):
            result = MUL[result][value]
    return result, tuple(flags)


def decoders():
    checks = 0
    for data in product(range(2), repeat=4):
        for addr, offset in product(range(4), repeat=2):
            y, flags = read(data, addr)
            permuted = [data[i ^ offset] for i in range(4)]
            value, changed = read(permuted, addr ^ offset)
            assert y == value == (1, 2)[data[addr]]
            assert all(changed[i] == flags[i ^ offset] for i in range(4))
            checks += 1
    joint = set()
    for a, b in product(range(4), repeat=2):
        joint.add(read([0]*4, a)[1]+read([0]*4, b)[1])
    assert len(joint) == 16 and all({v[j] for v in joint} == {0, 1} for j in range(8))
    print(f"{checks} translated phase reads, {len(joint)} joint messages on two sites")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    translated()
    annihilators()
    inconsistent_example()
    decoders()
