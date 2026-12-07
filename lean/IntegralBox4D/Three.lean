import Mathlib.Tactic

/-!
# The 3-dimensional input: Smith's box, with equality cases

For `W = 3232819590 = 2 · 3 · 5 · 7³ · 11 · 13⁴`, every sorted box `x ≤ y ≤ z` of volume `W`
has half-surface `xy + yz + zx ≥ 6644911`, with equality only for `(1183, 1617, 1690)` and
`(1274, 1365, 1859)`.

The inequality is R. Smith's (`integral-box-uniqueness`, `Counterexample.lean`); the proof below
follows his: boxes with `x ≤ 486` are excluded by a size bound, and the remaining range
`487 ≤ x ≤ 1478`, `x ≤ y ≤ 2576` is checked by the kernel. The check here additionally records
the equality cases.
-/

namespace IntegralBox4D

/-- Smith's three-dimensional counterexample volume. -/
def W : ℕ := 3232819590

/-- The property checked for a candidate pair `(x, y)` of smallest edges. -/
def Good3 (x y : ℕ) : Prop :=
  x ≤ y → W / x % y = 0 → y ≤ W / x / y →
    (6644911 < x * y + y * (W / x / y) + W / x / y * x ∨
      (x = 1183 ∧ y = 1617) ∨ (x = 1274 ∧ y = 1365))

instance (x y : ℕ) : Decidable (Good3 x y) := by unfold Good3; infer_instance

/-- The finite check, evaluated by the kernel. Only divisors `x ≥ 487` run the inner loop. -/
def check3 : Bool :=
  (List.range 1479).all fun x => !(487 ≤ x && W % x == 0) ||
    (List.range 2577).all fun y => decide (Good3 x y)

lemma check3_eq_true : check3 = true := by decide +kernel

lemma good3_of_check {x y : ℕ} (hx : x < 1479) (hx' : 487 ≤ x) (hdx : W % x = 0)
    (hy : y < 2577) : Good3 x y := by
  have h := check3_eq_true
  unfold check3 at h
  rw [List.all_eq_true] at h
  have hx2 := h x (List.mem_range.2 hx)
  have hguard : (!(487 ≤ x && W % x == 0)) = false := by simp [hx', hdx]
  rw [hguard, Bool.false_or, List.all_eq_true] at hx2
  exact of_decide_eq_true (hx2 y (List.mem_range.2 hy))

/-- **Smith's bound, with equality cases.** -/
theorem three_bound {x y z : ℕ} (hxy : x ≤ y) (hyz : y ≤ z) (h : x * y * z = W) :
    6644911 ≤ x * y + y * z + z * x ∧
      (x * y + y * z + z * x = 6644911 →
        (x = 1183 ∧ y = 1617 ∧ z = 1690) ∨ (x = 1274 ∧ y = 1365 ∧ z = 1859)) := by
  have hW : W = 3232819590 := rfl
  have hx : 0 < x := Nat.pos_of_ne_zero (by rintro rfl; simp [hW] at h)
  rcases Nat.lt_or_ge x 487 with hs | hb
  · -- small smallest edge: `yz = W / x` is already larger than the bound
    have : W ≤ 486 * (y * z) := by
      rw [← h, mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
    rw [hW] at this
    exact ⟨by omega, fun he => absurd he (by omega)⟩
  have hx' : x < 1479 := by
    by_contra! hc
    have : 1479 * 1479 * 1479 ≤ x * y * z :=
      Nat.mul_le_mul (Nat.mul_le_mul hc (hc.trans hxy)) (hc.trans (hxy.trans hyz))
    rw [h, hW] at this; omega
  have hy' : y < 2577 := by
    by_contra! hc
    have : 487 * 2577 * 2577 ≤ x * y * z :=
      Nat.mul_le_mul (Nat.mul_le_mul hb hc) (hc.trans hyz)
    rw [h, hW] at this; omega
  have hNx : W / x = y * z := by rw [← h, mul_assoc, Nat.mul_div_cancel_left _ hx]
  have hy0 : 0 < y := lt_of_lt_of_le hx hxy
  have hNxy : W / x / y = z := by rw [hNx, Nat.mul_div_cancel_left _ hy0]
  have hdx : W % x = 0 := Nat.mod_eq_zero_of_dvd ⟨y * z, by rw [← h, mul_assoc]⟩
  have hg := good3_of_check hx' hb hdx hy'
  have hdy : W / x % y = 0 := by rw [hNx]; simp
  have hyz' : y ≤ W / x / y := by rw [hNxy]; exact hyz
  have := hg hxy hdy hyz'
  rw [hNxy] at this
  rcases this with hlt | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hlt.le, fun he => absurd he (by omega)⟩
  · have hz : z = 1690 := by rw [hW] at h; omega
    subst hz
    exact ⟨by norm_num, fun _ => Or.inl ⟨rfl, rfl, rfl⟩⟩
  · have hz : z = 1859 := by rw [hW] at h; omega
    subst hz
    exact ⟨by norm_num, fun _ => Or.inr ⟨rfl, rfl, rfl⟩⟩

end IntegralBox4D
