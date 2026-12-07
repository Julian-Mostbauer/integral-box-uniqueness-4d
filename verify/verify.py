#!/usr/bin/env python3
"""Independent brute-force check of the two counterexamples.

Enumerates EVERY sorted box of the given volume (no 2D shortcut, no pruning) and reports the
minimal half-surface and all boxes attaining it. Pure Python, exact integer arithmetic.

  W  = 3232819590       (dimension 3, Smith's counterexample)
  V4 = 1009 * W         (dimension 4, this repository)
"""
import sys
import time

W = 3232819590
V4 = 1009 * W


def factor(n):
    f, p = {}, 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def divisors(n):
    ds = [1]
    for p, e in factor(n).items():
        ds = [d * p**k for d in ds for k in range(e + 1)]
    return sorted(ds)


def boxes(n, k, lo=1, D=None):
    """All sorted k-tuples lo <= x1 <= ... <= xk of divisors with product n."""
    if D is None:
        D = divisors(n)
    if k == 1:
        if n >= lo:
            yield (n,)
        return
    for x in D:
        if x < lo or n % x:
            continue
        if x**k > n:
            break
        for rest in boxes(n // x, k - 1, x, D):
            yield (x,) + rest


def half_surface(t):
    n = 1
    for x in t:
        n *= x
    return sum(n // x for x in t)


def minimisers(n, k):
    best, arg, count = None, [], 0
    for t in boxes(n, k):
        count += 1
        h = half_surface(t)
        if best is None or h < best:
            best, arg = h, [t]
        elif h == best:
            arg.append(t)
    return best, arg, count


if __name__ == "__main__":
    ok = True
    for n, k, expect in [
        (W, 3, {(1183, 1617, 1690), (1274, 1365, 1859)}),
        (V4, 4, {(1009, 1183, 1617, 1690), (1009, 1274, 1365, 1859)}),
    ]:
        t0 = time.time()
        best, arg, count = minimisers(n, k)
        good = set(arg) == expect
        ok &= good
        print(f"n={n} = {factor(n)}  dimension {k}: {count} boxes enumerated")
        print(f"  minimal half-surface {best}, attained exactly by {arg}"
              f"  [{'OK' if good else 'UNEXPECTED'}]  ({time.time() - t0:.1f} s)")
    sys.exit(0 if ok else 1)
