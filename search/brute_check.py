# Cross-check `tie4 one n` against brute force over all sorted 4-tuples of divisors:
# every n <= 3000, 303 random n < 2e5, 150 highly composite n <= 3e7 (products of primes <= 23),
# and 20 smooth n near 1e12 checked against the full enumeration in ../verify/verify.py.
import random, subprocess

def divisors(n):
    small = [d for d in range(1, int(n**0.5) + 1) if n % d == 0]
    return sorted(set(small + [n // d for d in small]))

def brute(n):
    D = divisors(n); best = None; S = set()
    for a in D:
        if a**4 > n: break
        for b in D:
            if b < a: continue
            if a * b**3 > n: break
            if (n // a) % b: continue
            m = n // (a * b)
            for c in D:
                if c < b: continue
                if c * c > m: break
                if m % c: continue
                d = m // c; v = n // a + n // b + n // c + n // d
                if best is None or v < best: best, S = v, set()
                if v == best: S.add((a, b, c, d))
    return best, S

random.seed(1)
tests = list(range(1, 3001)) + random.sample(range(3001, 200000), 300) + [720720, 1081080, 181440]
random.seed(7)
smooth = set()
while len(smooth) < 150:
    n = 1
    while True:
        p = random.choice([2, 3, 5, 7, 11, 13, 17, 19, 23])
        if n * p > 3 * 10**7: break
        n *= p
    if n > 1000: smooth.add(n)
tests += sorted(smooth)

import os, sys
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "verify"))
from verify import minimisers as full_enum
random.seed(11)
big = set()
while len(big) < 20:
    n = 1
    while n < 10**12:
        n *= random.choice([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31])
    if n <= 4 * 10**12: big.add(n)

bad = 0
for n in sorted(big):
    best, arg, _ = full_enum(n, 4)
    out = subprocess.run(["./tie4", "one", str(n)], capture_output=True, text=True).stdout
    hs = int(out.split("half_surface=")[1].split()[0])
    k = int(out.split("minimisers=")[1].split(":")[0])
    if hs != best or k != len(arg):
        bad += 1; print("MISMATCH", n, best, arg, out)
print("checked", len(big), "smooth volumes near 1e12 against full enumeration, mismatches", bad)

for n in tests:
    best, S = brute(n)
    out = subprocess.run(["./tie4", "one", str(n)], capture_output=True, text=True).stdout
    hs = int(out.split("half_surface=")[1].split()[0])
    k = int(out.split("minimisers=")[1].split(":")[0])
    if hs != best or k != len(S):
        bad += 1; print("MISMATCH", n, best, S, out)
print("checked", len(tests), "volumes, mismatches", bad)
