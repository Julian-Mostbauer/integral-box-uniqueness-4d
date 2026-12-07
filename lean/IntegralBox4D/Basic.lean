import Mathlib.Algebra.BigOperators.Fin

/-!
# Definitions

Copied verbatim from `FormalConjectures/Arxiv/2602.02349/IntegralBoxUniqueness.lean` in
google-deepmind/formal-conjectures (Apache-2.0), as also used in R. Smith's repository
`integral-box-uniqueness`. The `Decidable` instances are Smith's.
-/

namespace IntegralBoxUniqueness

/-- A finite domain containing every positive integer edge tuple of volume $n$. -/
abbrev SideTuple (n k : ℕ) := Fin k → Fin (n + 1)

/-- Half the surface of a box is the sum of the products of all but one of its edges. -/
def halfSurfaceArea {n k : ℕ} (d : SideTuple n k) : ℕ :=
  ∑ i : Fin k, ∏ j ∈ Finset.univ.erase i, (d j : ℕ)

/-- Admissible edge tuples are positive, sorted, and have product exactly the given volume. -/
def IsAdmissible {n k : ℕ} (d : SideTuple n k) : Prop :=
  (∀ i, 0 < (d i : ℕ)) ∧ Monotone d ∧ (∏ i, (d i : ℕ)) = n

instance {n k : ℕ} (d : SideTuple n k) : Decidable (IsAdmissible d) := by
  unfold IsAdmissible Monotone
  infer_instance

/-- An admissible tuple minimizes the surface among every admissible tuple of the same volume. -/
def IsMinimizer {n k : ℕ} (d : SideTuple n k) : Prop :=
  IsAdmissible d ∧
    ∀ e : SideTuple n k, IsAdmissible e → halfSurfaceArea d ≤ halfSurfaceArea e

end IntegralBoxUniqueness
