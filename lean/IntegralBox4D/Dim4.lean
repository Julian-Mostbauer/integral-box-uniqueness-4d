import IntegralBox4D.Basic
import IntegralBox4D.Three

/-!
# Theorem 2: the 4-dimensional counterexample

For `V4 = 1009 · W = 3261914966310`, the minimal-surface integral 4-boxes are exactly
`(1009, 1183, 1617, 1690)` and `(1009, 1274, 1365, 1859)`, with half-surface `9937534789`.

Proof. `1009` is prime and divides `V4` exactly once, so exactly one edge is `1009 m`, and the other
three edges `y ≤ z ≤ w` satisfy `m · yzw = W`. The half-surface is `yzw + 1009 m (yz + zw + wy)`.
* `m = 1`: this is `W + 1009 · (yz + zw + wy)`, and the three-dimensional bound (`three_bound`)
  applies, with its equality cases.
* `m ≥ 2`: AM-GM in the form `(p + q + r)³ ≥ 27 pqr`, applied to `yz, zw, wy`, gives
  `(yz + zw + wy)³ ≥ 27 (yzw)²`, and plain integer arithmetic (exact for `m = 2, 3`, crude for
  `m ≥ 4`) shows the half-surface exceeds `9937534789`.
-/

namespace IntegralBox4D

open IntegralBoxUniqueness

/-- The four-dimensional counterexample volume `1009 · W`. -/
def V4 : ℕ := 3261914966310

/-- The minimal half-surface for volume `V4`. -/
def T4 : ℕ := 9937534789

/-- AM-GM for three terms, cubed. -/
lemma amgm3 (p q r : ℕ) : 27 * (p * q * r) ≤ (p + q + r) ^ 3 := by
  have hp : (0 : ℤ) ≤ p := by positivity
  have hq : (0 : ℤ) ≤ q := by positivity
  have hr : (0 : ℤ) ≤ r := by positivity
  have hs : (0 : ℤ) ≤ p + q + r := by positivity
  zify
  nlinarith [mul_nonneg hs (sq_nonneg ((p : ℤ) - q)), mul_nonneg hs (sq_nonneg ((q : ℤ) - r)),
    mul_nonneg hs (sq_nonneg ((r : ℤ) - p)), mul_nonneg hp (sq_nonneg ((q : ℤ) - r)),
    mul_nonneg hq (sq_nonneg ((r : ℤ) - p)), mul_nonneg hr (sq_nonneg ((p : ℤ) - q))]

/-- The edge divisible by `1009` is `1009 m`; the other edges are `y ≤ z ≤ w`. -/
lemma split_bound {m y z w : ℕ} (hp : m * (y * z * w) = W) (hyz : y ≤ z) (hzw : z ≤ w) :
    T4 ≤ y * z * w + 1009 * m * (y * z + z * w + w * y) ∧
      (y * z * w + 1009 * m * (y * z + z * w + w * y) = T4 →
        m = 1 ∧ ((y = 1183 ∧ z = 1617 ∧ w = 1690) ∨ (y = 1274 ∧ z = 1365 ∧ w = 1859))) := by
  have hW : W = 3232819590 := rfl
  have hT : T4 = 9937534789 := rfl
  have hm0 : m ≠ 0 := by rintro rfl; simp [hW] at hp
  rcases Nat.lt_or_ge m 2 with hm | hm
  · -- `m = 1`: the three-dimensional bound
    have hm1 : m = 1 := by omega
    subst hm1
    have h3 := three_bound hyz hzw (by rw [← hp]; ring)
    have hu : y * z * w = 3232819590 := by rw [← hW, ← hp]; ring
    refine ⟨by rw [hT, hu]; nlinarith [h3.1], fun he => ⟨rfl, h3.2 ?_⟩⟩
    rw [hT, hu] at he
    omega
  · -- `m ≥ 2`: AM-GM and arithmetic
    have hamgm : 27 * (y * z * w) ^ 2 ≤ (y * z + z * w + w * y) ^ 3 := by
      have := amgm3 (y * z) (z * w) (w * y)
      calc 27 * (y * z * w) ^ 2 = 27 * (y * z * (z * w) * (w * y)) := by ring
        _ ≤ _ := this
    have hlt : T4 < y * z * w + 1009 * m * (y * z + z * w + w * y) := by
      by_contra hc
      push Not at hc
      rw [hT] at hc
      rcases Nat.lt_or_ge m 4 with hm4 | hm4
      · interval_cases m
        · have hu : y * z * w = 1616409795 := by rw [hW] at hp; omega
          have hS : y * z + z * w + w * y ≤ 4123451 := by rw [hu] at hc; omega
          rw [hu] at hamgm
          have := hamgm.trans (Nat.pow_le_pow_left hS 3)
          norm_num at this
        · have hu : y * z * w = 1077606530 := by rw [hW] at hp; omega
          have hS : y * z + z * w + w * y ≤ 2926966 := by rw [hu] at hc; omega
          rw [hu] at hamgm
          have := hamgm.trans (Nat.pow_le_pow_left hS 3)
          norm_num at this
      · have h1 : 1009 * m * (y * z + z * w + w * y) ≤ 9937534789 :=
          le_trans (Nat.le_add_left _ _) hc
        have h2 := Nat.pow_le_pow_left h1 3
        have h3 : 27 * 1009 ^ 3 * m * W ^ 2 ≤ (1009 * m * (y * z + z * w + w * y)) ^ 3 :=
          calc 27 * 1009 ^ 3 * m * W ^ 2 = 1009 ^ 3 * m ^ 3 * (27 * (y * z * w) ^ 2) := by
                rw [← hp]; ring
            _ ≤ 1009 ^ 3 * m ^ 3 * (y * z + z * w + w * y) ^ 3 := Nat.mul_le_mul_left _ hamgm
            _ = (1009 * m * (y * z + z * w + w * y)) ^ 3 := by ring
        have h4 : 27 * 1009 ^ 3 * 4 * W ^ 2 ≤ 27 * 1009 ^ 3 * m * W ^ 2 := by gcongr
        have := h4.trans (h3.trans h2)
        rw [hW] at this
        norm_num at this
    exact ⟨hlt.le, fun he => absurd he (ne_of_gt hlt)⟩

/-- **The four-dimensional bound, with equality cases**, for sorted edges. -/
theorem four_bound {a b c e : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hce : c ≤ e)
    (h : a * b * c * e = V4) :
    T4 ≤ b * c * e + a * c * e + a * b * e + a * b * c ∧
      (b * c * e + a * c * e + a * b * e + a * b * c = T4 →
        (a = 1009 ∧ b = 1183 ∧ c = 1617 ∧ e = 1690) ∨
          (a = 1009 ∧ b = 1274 ∧ c = 1365 ∧ e = 1859)) := by
  have hV : V4 = 1009 * W := rfl
  have hp : Nat.Prime 1009 := by norm_num
  have hdvd : 1009 ∣ a * b * c * e := ⟨W, by rw [h, hV]⟩
  rcases (Nat.Prime.dvd_mul hp).1 hdvd with h1 | he
  · rcases (Nat.Prime.dvd_mul hp).1 h1 with h2 | hc
    · rcases (Nat.Prime.dvd_mul hp).1 h2 with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · -- `1009 ∣ a`
        have hm : m * (b * c * e) = W :=
          Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 1009) (by rw [← hV, ← h]; ring)
        have key := split_bound hm hbc hce
        have hH : b * c * e + 1009 * m * c * e + 1009 * m * b * e + 1009 * m * b * c =
            b * c * e + 1009 * m * (b * c + c * e + e * b) := by ring
        rw [hH]
        refine ⟨key.1, fun heq => ?_⟩
        obtain ⟨rfl, hv⟩ := key.2 heq
        rcases hv with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
      · -- `1009 ∣ b`
        have hm : m * (a * c * e) = W :=
          Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 1009) (by rw [← hV, ← h]; ring)
        have key := split_bound hm (hab.trans hbc) hce
        have hH : 1009 * m * c * e + a * c * e + a * (1009 * m) * e + a * (1009 * m) * c =
            a * c * e + 1009 * m * (a * c + c * e + e * a) := by ring
        rw [hH]
        refine ⟨key.1, fun heq => ?_⟩
        obtain ⟨rfl, hv⟩ := key.2 heq
        rcases hv with ⟨h1, -, -⟩ | ⟨h1, -, -⟩ <;> omega
    · -- `1009 ∣ c`
      obtain ⟨m, rfl⟩ := hc
      have hm : m * (a * b * e) = W :=
        Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 1009) (by rw [← hV, ← h]; ring)
      have key := split_bound hm hab (hbc.trans hce)
      have hH : b * (1009 * m) * e + a * (1009 * m) * e + a * b * e + a * b * (1009 * m) =
          a * b * e + 1009 * m * (a * b + b * e + e * a) := by ring
      rw [hH]
      refine ⟨key.1, fun heq => ?_⟩
      obtain ⟨rfl, hv⟩ := key.2 heq
      rcases hv with ⟨-, h1, -⟩ | ⟨-, h1, -⟩ <;> omega
  · -- `1009 ∣ e`
    obtain ⟨m, rfl⟩ := he
    have hm : m * (a * b * c) = W :=
      Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 1009) (by rw [← hV, ← h]; ring)
    have key := split_bound hm hab hbc
    have hH : b * c * (1009 * m) + a * c * (1009 * m) + a * b * (1009 * m) + a * b * c =
        a * b * c + 1009 * m * (a * b + b * c + c * a) := by ring
    rw [hH]
    refine ⟨key.1, fun heq => ?_⟩
    obtain ⟨rfl, hv⟩ := key.2 heq
    rcases hv with ⟨-, -, h1⟩ | ⟨-, -, h1⟩ <;> omega

/-! ## The statement in the Formal Conjectures framework -/

/-- Half the surface of a 4-box, written out. -/
lemma halfSurfaceArea_four {n : ℕ} (d : SideTuple n 4) :
    halfSurfaceArea d = (d 1 : ℕ) * d 2 * d 3 + (d 0 : ℕ) * d 2 * d 3 + (d 0 : ℕ) * d 1 * d 3 +
      (d 0 : ℕ) * d 1 * d 2 := by
  simp only [halfSurfaceArea, Fin.sum_univ_four,
    (by decide : Finset.univ.erase (0 : Fin 4) = {1, 2, 3}),
    (by decide : Finset.univ.erase (1 : Fin 4) = {0, 2, 3}),
    (by decide : Finset.univ.erase (2 : Fin 4) = {0, 1, 3}),
    (by decide : Finset.univ.erase (3 : Fin 4) = {0, 1, 2})]
  simp [Finset.prod_insert, Finset.prod_singleton]
  ring

/-- Every admissible 4-box of `V4` has half-surface at least `T4`, with equality exactly for the
two boxes. -/
lemma admissible_bound {d : SideTuple V4 4} (hd : IsAdmissible d) :
    T4 ≤ halfSurfaceArea d ∧
      (halfSurfaceArea d = T4 →
        ((d 0 : ℕ) = 1009 ∧ (d 1 : ℕ) = 1183 ∧ (d 2 : ℕ) = 1617 ∧ (d 3 : ℕ) = 1690) ∨
          ((d 0 : ℕ) = 1009 ∧ (d 1 : ℕ) = 1274 ∧ (d 2 : ℕ) = 1365 ∧ (d 3 : ℕ) = 1859)) := by
  obtain ⟨-, hm, hp⟩ := hd
  rw [Fin.prod_univ_four] at hp
  rw [halfSurfaceArea_four]
  exact four_bound (hm (by decide : (0 : Fin 4) ≤ 1)) (hm (by decide : (1 : Fin 4) ≤ 2))
    (hm (by decide : (2 : Fin 4) ≤ 3)) hp

/-- The first minimal box. -/
def boxA : SideTuple V4 4 := ![1009, 1183, 1617, 1690]

/-- The second minimal box. -/
def boxB : SideTuple V4 4 := ![1009, 1274, 1365, 1859]

lemma boxA_admissible : IsAdmissible boxA := by decide +kernel

lemma boxB_admissible : IsAdmissible boxB := by decide +kernel

lemma boxA_hs : halfSurfaceArea boxA = T4 := by decide +kernel

lemma boxB_hs : halfSurfaceArea boxB = T4 := by decide +kernel

/-- **Theorem 2.** The minimal-surface 4-boxes of volume `V4` are exactly `boxA` and `boxB`. -/
theorem isMinimizer_iff (d : SideTuple V4 4) : IsMinimizer d ↔ d = boxA ∨ d = boxB := by
  constructor
  · rintro ⟨hd, hmin⟩
    have hle := hmin boxA boxA_admissible
    rw [boxA_hs] at hle
    have hb := admissible_bound hd
    rcases hb.2 (le_antisymm hle hb.1) with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩
    · left
      funext i
      fin_cases i <;> apply Fin.ext <;> simp [boxA, h0, h1, h2, h3, V4]
    · right
      funext i
      fin_cases i <;> apply Fin.ext <;> simp [boxB, h0, h1, h2, h3, V4]
  · rintro (rfl | rfl)
    · exact ⟨boxA_admissible, fun e he => boxA_hs ▸ (admissible_bound he).1⟩
    · exact ⟨boxB_admissible, fun e he => boxB_hs ▸ (admissible_bound he).1⟩

lemma boxA_ne_boxB : boxA ≠ boxB := by
  intro h
  have := congrFun h 1
  revert this
  decide

/-- Uniqueness fails for `V4` in dimension 4. -/
theorem not_unique_V4 : ¬ ∃! d : SideTuple V4 4, IsMinimizer d := by
  rintro ⟨d, -, hu⟩
  have hA := hu boxA ((isMinimizer_iff boxA).2 (Or.inl rfl))
  have hB := hu boxB ((isMinimizer_iff boxB).2 (Or.inr rfl))
  exact boxA_ne_boxB (hA.trans hB.symm)

/-- **Uniqueness fails in dimension 4**, in the Formal Conjectures formulation. -/
theorem not_minimum_surface_box_unique_dim4 :
    ¬ ∀ n : ℕ, 1 ≤ n → ∃! d : SideTuple n 4, IsMinimizer d :=
  fun h => not_unique_V4 (h V4 (by decide))

end IntegralBox4D
