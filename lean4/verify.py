#!/usr/bin/env python3
"""Exact finite diagnostics for main.tex. Run with python3 -I -B verify.py.

All arithmetic in the tests is rational or integral. Gaussian integers are
represented by integer pairs. No packages, data files or internet are used.
These checks do not certify the geometric or semiclassical limiting arguments.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial

COUNTS = Counter()


def check(label, result, *case):
    if not result:
        raise AssertionError((label, case))
    COUNTS[label] += 1


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def matvec(matrix, vector):
    return tuple(dot(row, vector) for row in matrix)


def add(a, b):
    return tuple(x+y for x, y in zip(a, b))


def score_test():
    # §2. U = J/2 - cyclic permutation. It fixes u. The four outcomes are
    # coordinate projections. Every transition has modulus 1/2. Scores are
    # measured in units log(3/2), so the second boundary has rational weights.
    U = tuple(tuple(F(1, 2) - (i == (j+1) % 4) for j in range(4))
              for i in range(4))
    u = (F(1, 2),)*4
    c = (1, -4, -5, -6)
    weight = tuple(F(3, 2)**a for a in c)
    Z = sum(weight)/2
    check("orthogonal signed transfer",
          all(dot(x, y) == (i == j)
              for i, x in enumerate(U) for j, y in enumerate(U)))
    check("invariant vector", matvec(U, u) == u and dot(u, u) == 1)
    check("two boundaries normalized", 0 < Z <= 1 and sum(c) < 0)

    def term(state, order):
        return matvec(U, tuple(v * a**order for v, a in zip(state, c)))

    # With one projector for each of the four coordinates, U P_b U P_a
    # has scalar coefficient u_b U_ba u_a. Reversal changes the sign.
    def entry(a, b):
        return u[b]*U[b][a]*u[a]

    check("ordered sign control", entry(0, 1) == -F(1, 8) and
          entry(1, 0) == F(1, 8))
    check("absolute mass is not probability",
          sum(abs(entry(i, j)) for i, j in product(range(4), repeat=2)) == 2)

    x, dx, ddx = u, (0,)*4, (0,)*4
    weighted = u
    for N in range(1, 9):
        # Differentiate a product iteratively with respect to z log(3/2).
        x, dx, ddx = (
            term(x, 0),
            add(term(dx, 0), term(x, 1)),
            add(add(term(ddx, 0), term(x, 2)), tuple(2*t for t in term(dx, 1))))
        weighted = matvec(U, tuple(v*w for v, w in zip(weighted, weight)))

        # Independent enumeration of every word and its signed scalar matrix
        # element. Common denominator is 2^(N+1). No probabilistic replacement.
        signed, absolute = Counter(), Counter()
        for word in product(range(4), repeat=N):
            flips = sum(b == (a+1) % 4 for a, b in zip(word, word[1:]))
            score = sum(c[i] for i in word)
            signed[score] += (-1)**flips
            absolute[score] += 1
        denominator = 2**(N+1)
        for j, vector in enumerate((x, dx, ddx)):
            derivative = F(sum(k**j * count for k, count in signed.items()), denominator)
            check("expanded word vs product derivative", derivative == dot(u, vector), N, j)
        check("normalization at zero", dot(u, x) == 1)
        check("single insertion average", dot(u, dx) == N*F(sum(c), 4))
        check("double insertion bound", abs(dot(u, ddx)) <= (N*max(map(abs, c)))**2)
        total = sum(count*F(3, 2)**k for k, count in signed.items()) / denominator
        upper = sum(count*F(3, 2)**k for k, count in absolute.items()) / denominator
        check("real tilt vs word expansion", total == dot(u, weighted))
        check("absolute right boundary", abs(total) <= upper == Z**N/2 <= 2*Z**N)
        check("weighted vector norm at real tilt",
              dot(weighted, weighted) <= (2*Z**N)**2)
        check("destructive interference", N == 1 or abs(total) < upper)

    # Suppressing stationarity changes the single-insertion identity already at N=2.
    e = (1, 0, 0, 0)
    wrong = dot(e, add(term(term(e, 0), 1), term(term(e, 1), 0)))
    check("noninvariant input control", wrong != 2*c[0])


def partition_test():
    # §2–3. A phase on each letter is a convex combination when the
    # partition is linear. Check the squared norm identity by polarization.
    phases = ((F(1), F(0)), (F(-1), F(0)), (F(3, 5), F(4, 5)),
              (F(-5, 13), F(12, 13)))
    for a in range(6):
        for b in range(6-a):
            q = (F(a, 5), F(b, 5), F(5-a-b, 5))
            for v in product(phases, repeat=3):
                avg = tuple(dot(q, z) for z in zip(*v))
                loss = sum(q[i]*q[j]*(2-2*dot(v[i], v[j]))
                           for i in range(3) for j in range(i))
                check("imaginary boundary convexity", 1-dot(avg, avg) == loss >= 0)
    a, b = F(3, 5), F(4, 5)
    check("square partition fails linear test", a*a + b*b == 1 < a+b)

    # On the real boundary take exp(J_i/2) = j_i. The one-step cancellation
    # and its N-fold factorization are checked separately, with unequal rates.
    for rates in ((2, 3, 7), (2, 5, 16), (9, 2, 5)):
        for prices in ((F(1, 2), F(1, 3), F(1, 6)),
                       (F(1, 2), F(1, 4), F(1, 10))):
            w = tuple(F(1, i) for i in rates)
            tilt = tuple(x*y for x, y in zip(prices, rates))
            check("letter cancellation", dot(w, tilt) == sum(prices) <= 1)
            for N in range(1, 7):
                mass = 0
                for word in product(range(3), repeat=N):
                    norm, coeff = F(1), F(1)
                    for i in word:
                        norm *= w[i]
                        coeff *= tilt[i]
                    mass += norm*coeff
                check("product price sum", mass == sum(prices)**N)
    # Entropy prices for cores and supplementary sets. All prices are
    # dyadic, allowing base-2 costs exactly, including the factor two.
    masses = (F(1, 2), F(1, 4), F(1, 8), F(1, 8))
    for costs in ((2, 3, 4, 4, 2, 2), (2, 3, 4, 4) + (5,)*16):
        check("price mass", sum(F(1, 2)**c for c in costs) == 1)
        for lost in product((F(0), F(1, 64), F(1, 16)), repeat=4):
            cores = tuple(m-x for m, x in zip(masses, lost))
            paid = dot(cores, costs[:4]) + sum(lost)*costs[-1]
            check("core and complement bound",
                  paid <= dot(masses, (1, 2, 3, 3)) + 1 + sum(lost)*max(costs))

    # L/N tends to T/K, and all remainder orders are chosen after K.
    for T, K, L in product((1, 3, 11, 37), (1, 2, 7, 23, 149),
                            (256, 1001, 4096, 65537)):
        N = K*L//T
        check("floor length", 0 <= K*L-N*T < T)
        check("prefactor per insertion", 0 <= F(L, N)-F(T, K) < F(T, K*N))
        for rate in (0, 1, 4, 27):
            p = 2 + K*rate//T
            check("weighted remainder power", p*L - rate*N > L)
            check("second derivative placement count", N + N*(N-1) == N*N)


def curvature_tests():
    # Coefficients of (1+u^2)sinh(u)-u cosh(u) and exp(x)-1-x.
    for j in range(26):
        a = F(1, factorial(2*j+1)) - F(1, factorial(2*j))
        if j:
            a += F(1, factorial(2*j-1))
        check("angular series", a == F(4*j*j, factorial(2*j+1)) and (j == 0 or a > 0))
        if j >= 2:
            check("exponential majorant", F(1, factorial(j)) > 0)
    # Freeze t=tanh(u) in [0,u]. Bound f''+2t f' after removing exp(-u^2).
    for u, part, eta, deriv in product((F(i, 8) for i in range(17)),
                                        (F(0), F(1, 2), F(1)),
                                        (F(0), F(1, 4), F(1)), (0, -2, -9)):
        t = u*part
        check("radial numerator", (1-2*u*u+2*t*u)*eta + u*deriv <= eta)
    # (2). The spectrum can be isotropic on each ergodic component and
    # yet have a strict AKN gain after averaging. The scalar family is
    # an algebra test, with no assertion of realization as quantum limits.
    for n, k, j in product(range(2, 14), (4, 8, 50), range(9)):
        b, low, mass = F(k+1, k), F(k-1, k), F(j, 8)
        for last in (low, F(1), b):
            det = n*b*mass + (1-mass)*(last+(n-1)*low)
            old = det - n*b/2
            gain = det/2 - old
            check("mixture gain", gain == (1-mass)*(n*b-last-(n-1)*low)/2)
            check("equality criterion", gain >= 0 and ((gain == 0) == (j == 8)))

    rows = [(2*l-2, 1, l, l-1) for l in range(2, 16)]
    rows += [(4*l-4, 3, 2*l+1, 2*l-2) for l in range(2, 16)]
    rows += [(8, 7, 11, 4)]
    for m, r, target, expected in rows:
        n, det = m+r, m+2*r
        check("rank-one bound", det-n == r and F(det, 2) == target)
        check("strict rank-one gain", target-r == expected == F(m, 2) > 0)


def thin_tube_tests():
    # §5.3. Two transverse directions. The matrix checks use symmetric
    # forms in noncommuting frames. A finite discretization tests the
    # order of comparison in (16) independently of the differential proof.
    I = ((F(1), F(0)), (F(0), F(1)))

    def plus(a, b):
        return tuple(add(x, y) for x, y in zip(a, b))

    def scale(t, a):
        return tuple(tuple(t*y for y in x) for x in a)

    def minus(a, b):
        return plus(a, scale(-1, b))

    def times(a, b):
        return tuple(tuple(dot(x, y) for y in zip(*b)) for x in a)

    def tr(a):
        return a[0][0] + a[1][1]

    def det(a):
        return a[0][0]*a[1][1] - a[0][1]*a[1][0]

    def psd(a):
        return (a[1][0] == a[0][1] and a[0][0] >= 0 and
                a[1][1] >= 0 and det(a) >= 0)

    def inverse(a):
        (u, v), (w, z) = a
        return scale(F(1)/det(a), ((z, -v), (-w, u)))

    def step(shape, curvature):
        # Minimize x^T(shape+C)x + |w-x|^2 by completing the square.
        total = plus(I, plus(shape, curvature))
        check("positive discrete index form", psd(total) and det(total) > 0)
        inv = inverse(total)
        check("Schur complement inverse", times(total, inv) == I)
        return minus(I, inv)

    c0 = ((F(2), F(1, 3)), (F(1, 3), F(1)))
    c1 = ((F(1), -F(1, 4)), (-F(1, 4), F(3)))
    check("curvature matrices do not commute", times(c0, c1) != times(c1, c0))
    for weights in product((0, F(1, 2), 1), repeat=4):
        lower, upper = I, I
        for i, a in enumerate(weights):
            c = (c0, c1)[i % 2]
            lower = step(lower, c)
            upper = step(upper, plus(c, scale(F(a)/16, I)))
            check("discrete index comparison", psd(minus(upper, lower)))
        check("strict trace when perturbed", (tr(upper) > tr(lower)) == (sum(weights) > 0))
    first, second = ((5, 0), (0, 1)), ((3, 0), (0, 4))
    check("trace alone fails comparison", tr(second) > tr(first) and
          not psd(minus(step(I, second), step(I, first))))
    base = ((F(1), F(0)), (F(0), F(5, 4)))
    for j in range(1, 17):
        for a in (-2, -1, 1, 2):
            z = scale(F(1, 16*j), ((1, a), (a, a*a)))
            high = plus(base, z)
            check("bounded positive shapes", psd(z) and psd(minus(scale(2, I), high)))
            mixed = plus(times(high, z), times(z, base))
            check("matrix Riccati difference",
                  mixed == minus(times(high, high), times(base, base)))
            check("Riccati trace gain", 0 < tr(mixed) <= 4*tr(z))
            check("left right factors matter",
                  mixed != plus(times(high, z), times(base, z)))
    for n, den, j in product(range(2, 13), (10, 1000), range(17)):
        old, gap, theta = F(n), F(n, 16*den), F(j, 16)
        orbit = old - gap/2
        new = orbit + 2*gap
        bound = (1-theta)*old + theta*new
        check("orbit concentration inequality", (bound >= new) == (theta == 1))


# §7. Work with the unnormalized Fourier matrix (2F). Each application
# increases the common power-of-two denominator by one.
def iphase(x, j):
    a, b = x
    return ((a, b), (-b, a), (-a, -b), (b, -a))[j % 4]


def gram(v):
    return sum(a*a+b*b for a, b in v.values())


def visit(columns, a):
    """Apply (2V) P_a explicitly to the digit-basis matrix."""
    result = {}
    for source, column in columns.items():
        image = {}
        for state, scalar in column.items():
            if state[0] == a:
                for j in range(4):
                    # Different tails remain disjoint at fixed a.
                    dest = state[1:] + (j,)
                    if dest in image:
                        raise AssertionError("unexpected duplicate transition")
                    image[dest] = iphase(scalar, a*j)
        if image:
            result[source] = image
    return result


def walsh_tests():
    for i, j in product(range(4), repeat=2):
        row = [iphase((1, 0), (i-j)*l) for l in range(4)]
        check("Fourier orthogonality", tuple(map(sum, zip(*row))) ==
              (4*(i == j), 0))
    for k in (1, 2, 3):
        states = tuple(product(range(4), repeat=k))
        support = set(product((0, 2), repeat=k))
        # Apply the full unprojected shift to the unnormalized even-digit state.
        image = defaultdict(lambda: (0, 0))
        for state in support:
            for j in range(4):
                out = state[1:] + (j,)
                image[out] = add(image[out], iphase((1, 0), j*state[0]))
        check("invariant Walsh state", all(image[x] == (2*(x in support), 0)
                                          for x in states))

        def descend(columns, word, limit):
            n = len(word)
            if n:
                size = sum(len(v) for v in columns.values())
                union = {x for v in columns.values() for x in v}
                check("orthogonal surviving columns", len(union) == size, k, word)
                norm2 = F(max(map(gram, columns.values())), 4**n)
                check("exact ordered norm", norm2 == F(1, 4**max(0, n-k)), k, word)
                check("all-time word inequality", norm2 <= F(4**k, 4**n))
                if n <= k:
                    surviving = {x for x in states if x[:n] == word}
                    check("block projector", set(columns) == surviving)
                    prob = F(len(surviving & support), len(support))
                    expected = F(1, 2**n) if all(a % 2 == 0 for a in word) else 0
                    check("fair two-digit cylinders", prob == expected)
            if n < limit:
                for a in range(4):
                    descend(visit(columns, a), word + (a,), limit)

        descend({x: {x: (1, 0)} for x in states}, (), 6)

    for k in (4, 10, 32):
        for T in (1, 2, k//2):
            for N in (1, 2, 3, 5, 16, 511):
                for m, r in ((2, 1), (4, 3), (8, 7), (4, 0)):
                    # Negative base-2 log of norm and entropy in bits.
                    loss = m*max(0, N*T-k) + r*max(0, 2*N*T-k)
                    check("two-rate tensor dispersion",
                          loss >= (m+2*r)*N*T - (m+r)*k)
                    supported = 2**(T*m) * 2**(2*T*r)
                    all_words = 4**(T*m) * 4**(2*T*r)
                    check("two-rate exact half", supported*supported == all_words)


def main():
    score_test()
    partition_test()
    curvature_tests()
    thin_tube_tests()
    walsh_tests()
    for label, count in sorted(COUNTS.items()):
        print(f"{count:6d}  {label}")
    print(f"PASS  {sum(COUNTS.values())} exact finite checks in {len(COUNTS)} groups")
    print("Finite diagnostics only. No entropy theorem or positive gap is machine-certified.")


if __name__ == "__main__":
    main()
