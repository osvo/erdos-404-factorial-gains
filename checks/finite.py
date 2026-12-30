"""Finite parts of the jet estimate. Python 3.10+ and no external packages.

The two implementations for 3 use different evaluations of the rising
factorial sums. The second uses Horner evaluation for values and
first derivatives, followed by pairwise integer congruences.
"""
import json
from collections import Counter
from math import isqrt
from itertools import product


def small_prime_bound(p):
    # Require all subset sums on the selected positions to differ at -p mod p^2.
    q = p*p
    R = {0}
    w = 1
    used = []
    for i in range(min(13, p)):
        if i:
            w = w*(i-p) % q
        T = {(s+w) % q for s in R}
        if R.isdisjoint(T):
            R.update(T)
            used.append(i)
    assert len(R) == 1 << len(used)
    assert len(R)**(p-1) > p**p
    return used


def evaluate(x):
    # Forward recurrence in the ring of values and first derivatives.
    pol = [(0, 0)]
    w, d = 1, 0
    for i in range(9):
        pol += [(s+w, t+d) for s, t in pol]
        w, d = (x+i+1)*w, (x+i+1)*d+w
    return pol, w, d


def jet_histogram(x):
    pol, w, d = evaluate(x)
    if x == -9:
        pairs = [(s % 729, t % 9) for s, t in pol]
    else:
        q = 81
        assert w % q == 0 and (w//q) % 3
        e = d * pow(w//q, -1, q) % q
        pairs = [(s % q, (t-e*(s//q)) % q) for s, t in pol]
    return Counter(Counter(pairs).values())


def direct(x):
    # Horner evaluation, then test the difference of each pair directly.
    pol = []
    for bits in product((0, 1), repeat=9):
        s, t = 0, 0
        for i in reversed(range(9)):
            t = s + (x+i+1)*t
            s = bits[i] + (x+i+1)*s
        pol.append((s, t))
    ws = list(range(x+1, x+10))
    w = 1
    for y in ws:
        w *= y
    d = sum(w//y for y in ws) if x != -9 else 0
    hist = Counter()
    for s, t in pol:
        if x == -9:
            c = sum((s-u) % 729 == 0 and (t-v) % 9 == 0 for u, v in pol)
        else:
            c = sum((s-u) % 81 == 0 and ((t-v)*w-(s-u)*d) % 6561 == 0
                    for u, v in pol)
        hist[c] += 1
    assert all(k and v % k == 0 for k, v in hist.items())
    return Counter({k: v//k for k, v in hist.items()})


def main():
    if not __debug__:
        raise RuntimeError("Run without Python's -O optimization flag")
    checks = {p: small_prime_bound(p) for p in range(5, 4096)
              if all(p % i for i in range(2, isqrt(p)+1))}
    assert len(checks) == 562
    cases = [x for x in range(0, 729, 9) if (x+9) % 27]
    assert len(cases) == 54
    hists = {}
    for x in [-9] + cases:
        a, b = jet_histogram(x), direct(x)
        assert a == b and sum(i*q for i,q in a.items()) == 512
        assert max(a) <= (2 if x == -9 else 3)
        hists[x] = dict(sorted(a.items()))
    print(json.dumps(dict(primes_checked=len(checks), highest_position=max(map(max,checks.values())),
                          ordinary_cases=len(cases), masks_per_case=512,
                          jet_histograms=hists, distinct_positions=checks),
                     separators=(',', ':')))


if __name__ == '__main__':
    main()
