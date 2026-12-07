# Minimum-surface integral boxes in dimension 4: the smallest counterexample to uniqueness

Rotgé and Tenenbaum ([arXiv:2602.02349](https://arxiv.org/abs/2602.02349)) asked whether, for
every volume $n$ and dimension $k$, the integral box of volume $n$ with minimal surface is unique
up to the order of its edges. Their numerical tests found uniqueness for $k \in \{3,4,5\}$ and
$n \le 10^8$. Smith ([integral-box-uniqueness](https://github.com/robertbsmith/integral-box-uniqueness))
answered the question negatively in dimension 3 with

$$W = 3232819590 = 2 \cdot 3 \cdot 5 \cdot 7^3 \cdot 11 \cdot 13^4,$$

whose minimal boxes are $1183 \times 1617 \times 1690$ and $1274 \times 1365 \times 1859$.

This repository settles **dimension 4**.

## Results

**Theorem 1 (every dimension $\ge 3$).** For every $k \ge 3$ some volume has two or more minimal
$k$-boxes, and for every $k \ge 4$ infinitely many volumes do. If $N$ has several minimal
$(k-1)$-boxes and $q > N$ is prime, then the minimal $k$-boxes of $qN$ are exactly those boxes with
an extra edge $q$. (In dimension 3 only Smith's $W$ is known.)

**Theorem 2 (an explicit 4D counterexample).** For

$$V_4 = 1009 \cdot W = 3261914966310 = 2 \cdot 3 \cdot 5 \cdot 7^3 \cdot 11 \cdot 13^4 \cdot 1009$$

the boxes

$$1009 \times 1183 \times 1617 \times 1690 \quad\text{and}\quad 1009 \times 1274 \times 1365 \times 1859$$

are exactly the boxes of minimal surface. Both have half-surface
$\sum_h \prod_{l \ne h} d_l = 9937534789$. The same holds with 1009 replaced by any prime $q \ge 1000$.

**Theorem 3 (smallest; computer-assisted).** No $n < V_4$ has two minimal 4-boxes. So $V_4$ is
the **smallest counterexample in dimension 4**. It is the lift of the smallest 3D counterexample,
with the smallest prime that works. This extends the earlier checks, which reached $n \le 10^8$, by a
factor of about $3 \cdot 10^4$.

The proofs are in [`paper/note.tex`](paper/note.tex).

## What each result rests on

| Result | Relies on |
|---|---|
| Theorem 1 | **Formally verified in Lean** ([`lean/`](lean)) |
| Theorem 2 | **Formally verified in Lean** ([`lean/`](lean)); independently, a full enumeration of all 30,300 sorted 4-boxes of $V_4$ ([`verify/verify.py`](verify/verify.py), under a second) |
| Theorem 3 | Pruning lemmas (**formally verified in Lean**), Smith's computer search (no 3D tie other than $W$ below $10^{10}$), and the exact search program [`search/tie4.c`](search/tie4.c) |

## Lean formalisation

[`lean/`](lean) is a Lean 4 + Mathlib development with the same toolchain as Smith's repository.
Every theorem below depends only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`: no `sorry`, no `native_decide`.

| Lean theorem | Statement |
|---|---|
| `three_bound` ([`Three.lean`](lean/IntegralBox4D/Three.lean)) | Every sorted 3-box of $W$ has half-surface $\ge 6644911$, with equality only for Smith's two boxes. This follows Smith's proof, with the finite kernel check extended to the equality cases. |
| `isMinimizer_iff` ([`Dim4.lean`](lean/IntegralBox4D/Dim4.lean)) | **Theorem 2**: in the Formal Conjectures definitions, the minimal 4-boxes of $V_4$ are exactly the two boxes above. |
| `not_minimum_surface_box_unique_dim4` | Uniqueness fails in dimension 4 (the Formal Conjectures statement with $k = 4$). |
| `lift` ([`Lift.lean`](lean/IntegralBox4D/Lift.lean)) | The lifting theorem. |
| `not_minimum_surface_box_unique_of_three_le`, `exists_large_not_unique` ([`Bridge.lean`](lean/IntegralBox4D/Bridge.lean)) | **Theorem 1**: uniqueness fails in every dimension $k \ge 3$, and for arbitrarily large volumes in every $k \ge 4$. |
| `exchange`, `edge_eq_of_lt_pow`, `modEq_of_simple`, `simple_edges_eq`, `skip_rule` ([`Pruning.lean`](lean/IntegralBox4D/Pruning.lean)), `prime_pow_unique` ([`PrimePow.lean`](lean/IntegralBox4D/PrimePow.lean)) | The lemmas behind the search for Theorem 3. `skip_rule` takes Smith's 3D search result as a hypothesis. |

```text
cd lean
lake exe cache get
lake build
```

## Reproduce

Independent check of the two counterexamples (pure Python, exact):

```text
python3 verify/verify.py
```

The search for Theorem 3 took about one hour on 16 threads; the logs are in [`runs/`](runs):

```text
cd search
gcc -O3 -march=native -fopenmp -o tie4 tie4.c -lm
python3 brute_check.py                                   # program vs brute force
./tie4 mult 3232819590 1 1010                            # e*W, e <= 1009: only e = 1009 is a tie
./tie4 smooth 100000000000  3232819590 10000000000
./tie4 smooth 600000000000  3232819590 10000000000 100000000000
./tie4 smooth 1600000000000 3232819590 10000000000 600000000000
./tie4 smooth 3261914966310 3232819590 10000000000 1600000000000   # finds exactly V4
```

The `smooth` mode does not enumerate every $n$. It skips the $n$ that the note's pruning lemmas
rule out: prime powers, and $n$ with a large prime factor $P$ for which any tie would force a 3D
tie of a volume below $10^{10}$ other than $W$. It minimises every other $n$ exactly and reports all minimal boxes.

## Independent review

A second Claude Code agent, started from a fresh context and asked to assume nothing was correct,
reviewed the proofs and the code and reimplemented the search independently. It confirmed
Theorems 1 and 2, and confirmed Theorem 3 with minor caveats, which have since been fixed. Its full
report, programs and logs, and a list of the changes made in response, are in [`review/`](review).

## Correction

An earlier version claimed infinitely many ties in every dimension $k \ge 3$. That is wrong for
$k = 3$: the lifting goes from dimension $k-1$ to $k$, and dimension 2 has no ties, so in dimension 3
only Smith's $W$ is known. The error was found while formalising Theorem 1 in Lean. Neither the
independent review nor the earlier checks had caught it.

## Open questions

- Is there a 4D tie whose two minimal boxes have **no edge in common**? Every 4D tie up to $V_4$
  shares an edge.
- Is the minimal 4-box unique whenever $n$ has at most three distinct prime factors (the 3D analogue
  is Smith's four-primes proposition)?

## Credits

The question is due to J. Rotgé and G. Tenenbaum. The 3D counterexample, its Lean proof and the 3D
searches are due to R. Smith, and `search/tie4.c` follows the layout of his `tie3_seg.c`. The
exchange lemma used in the pruning is Lemma 2.1 of Rotgé–Tenenbaum.

By Julian Mostbauer. The arguments, programs and searches here were developed with
[Claude Code](https://claude.com/claude-code) (Claude Opus 5.5, Anthropic), working under the
author's direction.

Licensed under the Apache License 2.0, like the upstream repository.
