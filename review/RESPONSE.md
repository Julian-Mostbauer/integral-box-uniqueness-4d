# Response to the independent review

[`REVIEW.md`](REVIEW.md) is an adversarial review of this repository. It was written by a second
Claude Code agent (Claude Opus 5.5) that started from a fresh context, had no access to the
conversation in which the results were developed, and was told to assume nothing was correct. It is
included unedited. Its programs ([`exact4.c`](exact4.c), [`smooth4.c`](smooth4.c),
[`smooth4_count.c`](smooth4_count.c), [`harness.c`](harness.c), [`thm2_check.py`](thm2_check.py))
and its logs ([`logs/`](logs)) are included as well. Paths in the report refer to the reviewer's
working directory. The large sample files it mentions (`sample_*.txt`, `small_*.txt`, `big_*.txt`,
about 30 MB in total) are not included.

**Verdicts:** Theorems 1 and 2 confirmed. Theorem 3 confirmed with caveats. No fatal or significant
issues were found. Independently of `tie4.c`, the reviewer found:
- no 4D ties for any $n\le10^9$, by full enumeration without pruning;
- for each of the four search chunks up to $V_4$, the same set of volumes selected for exact
  minimisation as `tie4.c` selects (same counts);
- zero mismatches between `tie4.c`'s minimisation and full enumeration on about 331,000 volumes, up
  to $5\cdot10^{16}$.

## Changes made in response

| Item | Change |
|---|---|
| M1: volumes $n<16$ not covered | `brute_check.py` now checks every $n\le3000$ against brute force, and the note says so. |
| M2: Smith's search covers $n<10^{10}$, but the skip rule used $n/P\le10^{10}$ | The note and `tie4.c` now use the strict $n/P<10^{10}$. The only $n\le V_4$ affected is $n=317\cdot10^{10}$, which has the unique minimal box $(1250,1250,1280,1585)$ (checked with `tie4 one`), as the note now records. The logged runs used the old rule; this one volume is the only difference. |
| M3: "smooth $n$ visited" column is cumulative | The column header now says "smooth $n\le$ upper end visited". |
| M4: code uses smoothness bound $\lfloor X^{1/4}\rfloor+1$ | Stated in the note and in the code header (a harmless superset). |
| C1, C2: letter clashes | The prime multiplier is $q$, and the product index is $l$. |
| C3: $P^-(1)$ | The convention $P^-(1)=+\infty$ is added. |
| C4: "prime $P$" | Added to the lemma. |
| C5: ambiguous skip-rule wording | Reworded ("either … or both …"). |
| C6: monotonicity of the cut-offs | Spelled out with the derivatives. |
| C7: stale comments in `tie4.c` | Fixed. |
| C8 | No change (not an error). |
| C9: tests only at small $n$ | `brute_check.py` now also checks 20 smooth volumes near $10^{12}$ against the full enumeration in `verify/verify.py`. |

## Later correction (not raised by the review)

Theorem 1 originally claimed infinitely many ties in every dimension $k \ge 3$. That is wrong for
$k = 3$, and the review did not catch it. It was found while formalising the proof in Lean. The
corrected statement is: a tie in every dimension $k \ge 3$, and infinitely many in every $k \ge 4$.
