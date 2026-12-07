import IntegralBox4D.Lift
import Mathlib

/-!
# The pruning lemmas behind Theorem 3

These are the mathematical facts the search for the smallest 4D counterexample relies on (the
search itself, about `1.26 · 10⁹` exact minimisations, is not formalised).

* `exchange`: in a minimal box, if `m ≥ 2` divides an edge `x`, then `x ≤ a m` for every other
  edge `a` (moving the factor `m` from `x` to `a` would otherwise lower the surface). This is
  Rotgé–Tenenbaum's Lemma 2.1, for an arbitrary factor `m` instead of the smallest prime.
* `edge_eq_of_lt_pow`: if a prime `P ∣ n` has `n < P⁴`, every edge of a minimal 4-box divisible by
  `P` equals `P`.
* `modEq_of_simple`: if `P ∥ n` and two boxes have equal surface, their `P`-edges `Pm, Pm'` satisfy
  `m ≡ m' (mod P)`.
* `simple_edges_eq`: if moreover `n ≤ P⁵`, two minimal 4-boxes have the same `P`-edge.
* `skip_rule`: assuming Smith's 3D search result as a hypothesis, the volumes skipped by the search
  have a unique minimal 4-box.
-/

namespace IntegralBox4D

lemma hs_two (a b : ℕ) (r : Multiset ℕ) :
    hs (a ::ₘ b ::ₘ r) = r.prod * (a + b) + a * b * hs r := by
  rw [hs_cons, hs_cons, Multiset.prod_cons]; ring

/-- **Exchange lemma** (Rotgé–Tenenbaum, Lemma 2.1, for any factor `m ≥ 2`). -/
theorem exchange {n k a x m : ℕ} {r : Multiset ℕ} (h : IsMinBox n k (a ::ₘ x ::ₘ r))
    (hm : 2 ≤ m) (hmx : m ∣ x) : x ≤ a * m := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c, rfl⟩ := hmx
  obtain ⟨⟨hk, hpos, hprod⟩, hmin⟩ := h
  have ha : 0 < a := hpos a (by simp)
  have hc : 0 < c := Nat.pos_of_mul_pos_left (hpos (m * c) (by simp))
  have hac : a < c := by
    have : a * m < c * m := by linarith [mul_comm m c]
    exact Nat.lt_of_mul_lt_mul_right this
  have hbox : IsBox n k (a * m ::ₘ c ::ₘ r) := by
    refine ⟨by simpa using hk, ?_, ?_⟩
    · intro y hy
      simp only [Multiset.mem_cons] at hy
      rcases hy with rfl | rfl | hy
      · exact Nat.mul_pos ha (by omega)
      · exact hc
      · exact hpos y (by simp [hy])
    · rw [← hprod]; simp only [Multiset.prod_cons]; ring
  have hle := hmin _ hbox
  rw [hs_two, hs_two] at hle
  have hr : 0 < r.prod := Multiset.prod_pos (fun y hy => hpos y (by simp [hy]))
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by omega⟩
  have key : a * (j + 2) + c < a + (j + 2) * c := by nlinarith [Nat.mul_le_mul_left j hac.le]
  have := Nat.mul_lt_mul_of_pos_left key hr
  nlinarith

/-- The exchange lemma for two distinct occurrences in a minimal box. -/
theorem exchange_of_mem {n k a x m : ℕ} {s : Multiset ℕ} (h : IsMinBox n k s) (ha : a ∈ s)
    (hx : x ∈ s.erase a) (hm : 2 ≤ m) (hmx : m ∣ x) : x ≤ a * m := by
  have hs : s = a ::ₘ x ::ₘ (s.erase a).erase x := by
    rw [Multiset.cons_erase hx, Multiset.cons_erase ha]
  rw [hs] at h
  exact exchange h hm hmx

/-- If an edge `P m` with `m ≥ 2` occurs in a minimal box, every other edge is at least `P`. -/
lemma others_ge {n k P m : ℕ} {s : Multiset ℕ} (h : IsMinBox n k s) (hx : P * m ∈ s)
    (hm : 2 ≤ m) : ∀ a ∈ s.erase (P * m), P ≤ a := by
  intro a ha
  have ha' : a ∈ s := Multiset.mem_of_mem_erase ha
  have hx' : P * m ∈ s.erase a := by
    rcases eq_or_ne a (P * m) with rfl | hne
    · exact ha  -- two copies of `P m`
    · exact (Multiset.mem_erase_of_ne hne.symm).2 hx
  have := exchange_of_mem h ha' hx' hm (dvd_mul_left m P)
  exact Nat.le_of_mul_le_mul_right this (by omega)

/-- If an edge `P m` with `m ≥ 2` occurs in a minimal `k`-box of `n` (`k ≥ 1`), then
`n ≥ P m · P^(k-1)`. -/
lemma volume_ge {n k P m : ℕ} {s : Multiset ℕ} (h : IsMinBox n k s) (hx : P * m ∈ s)
    (hm : 2 ≤ m) : P * m * P ^ (k - 1) ≤ n := by
  have hcard : Multiset.card (s.erase (P * m)) = k - 1 := by
    rw [Multiset.card_erase_of_mem hx, h.1.1]; rfl
  have hpow := Multiset.pow_card_le_prod (others_ge h hx hm)
  rw [hcard] at hpow
  rw [← h.1.2.2, ← Multiset.prod_erase hx]
  exact Nat.mul_le_mul_left _ hpow

/-- **Lemma (`P⁴ > n`).** Every edge of a minimal 4-box divisible by `P` equals `P`. -/
theorem edge_eq_of_lt_pow {n P x : ℕ} {s : Multiset ℕ} (h : IsMinBox n 4 s) (hP : 0 < P)
    (hn : n < P ^ 4) (hx : x ∈ s) (hPx : P ∣ x) : x = P := by
  obtain ⟨m, rfl⟩ := hPx
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (h.1.2.1 _ hx)
  rcases Nat.lt_or_ge m 2 with hm | hm
  · have : m = 1 := by omega
    subst this; ring
  · have h1 : P * m * P ^ 3 ≤ n := volume_ge h hx hm
    have h2 : P * 2 * P ^ 3 ≤ P * m * P ^ 3 := by gcongr
    have h3 : P * 2 * P ^ 3 = 2 * P ^ 4 := by ring
    have h4 := pow_pos hP 4
    omega

/-- Some edge of a box is divisible by a prime dividing the volume. -/
lemma exists_edge_dvd {n k P : ℕ} {s : Multiset ℕ} (hs : IsBox n k s) (hP : P.Prime)
    (hPn : P ∣ n) : ∃ x ∈ s, P ∣ x :=
  (Nat.prime_iff.1 hP).exists_mem_multiset_dvd (by rw [hs.2.2]; exact hPn)

/-- **Lemma (simple primes).** If `P ∥ n` and two `k`-boxes of `n` have equal surface, their
edges `P m` and `P m'` satisfy `m ≡ m' (mod P)`. -/
theorem modEq_of_simple {n k P m m' : ℕ} {s s' : Multiset ℕ} (hP : P.Prime)
    (hsimple : ¬ P ^ 2 ∣ n) (hb : IsBox n k s) (hb' : IsBox n k s') (heq : hs s = hs s')
    (hx : P * m ∈ s) (hx' : P * m' ∈ s') : m ≡ m' [MOD P] := by
  have := Fact.mk hP
  set r := s.erase (P * m)
  set r' := s'.erase (P * m')
  have e : s = P * m ::ₘ r := (Multiset.cons_erase hx).symm
  have e' : s' = P * m' ::ₘ r' := (Multiset.cons_erase hx').symm
  have hn : P * m * r.prod = n := by rw [← hb.2.2, e, Multiset.prod_cons]
  have hn' : P * m' * r'.prod = n := by rw [← hb'.2.2, e', Multiset.prod_cons]
  -- `P ∤ r.prod`, since otherwise `P² ∣ n`
  have hR : (r.prod : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    rintro ⟨c, hc⟩
    exact hsimple ⟨m * c, by rw [← hn, hc]; ring⟩
  -- the surfaces agree modulo `P`, so `r.prod ≡ r'.prod`
  have hRR : (r.prod : ZMod P) = r'.prod := by
    have := congrArg (fun t : ℕ => (t : ZMod P)) heq
    simp only [e, e', hs_cons, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero] at this
    exact this
  -- and `m · r.prod = m' · r'.prod = n / P`
  have hmm : (m : ZMod P) * r.prod = m' * r'.prod := by
    have : m * r.prod = m' * r'.prod := by
      apply Nat.eq_of_mul_eq_mul_left hP.pos
      rw [← mul_assoc, ← mul_assoc, hn, hn']
    exact_mod_cast congrArg (fun t : ℕ => (t : ZMod P)) this
  rw [← hRR] at hmm
  have := mul_right_cancel₀ hR hmm
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 this

/-- **Lemma (`P ∥ n`, `n ≤ P⁵`).** Two minimal 4-boxes of `n` have the same edge divisible by
`P`. -/
theorem simple_edges_eq {n P m m' : ℕ} {s s' : Multiset ℕ} (hP : P.Prime)
    (hsimple : ¬ P ^ 2 ∣ n) (hn : n ≤ P ^ 5) (h : IsMinBox n 4 s) (h' : IsMinBox n 4 s')
    (hx : P * m ∈ s) (hx' : P * m' ∈ s') : m = m' := by
  have heq : hs s = hs s' := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
  have hmod := modEq_of_simple hP hsimple h.1 h'.1 heq hx hx'
  have hm0 : 0 < m := Nat.pos_of_mul_pos_left (h.1.2.1 _ hx)
  have hm0' : 0 < m' := Nat.pos_of_mul_pos_left (h'.1.2.1 _ hx')
  -- if the edges differ, one of `m, m'` is at least `P + 1`
  have big : ∀ {u v : ℕ} {t : Multiset ℕ}, IsMinBox n 4 t → P * v ∈ t → 0 < u → u < v →
      u ≡ v [MOD P] → False := by
    intro u v t ht hv hu huv hmodu
    have hdvd : P ∣ v - u := (Nat.modEq_iff_dvd' huv.le).1 hmodu
    have hge : P ≤ v - u := Nat.le_of_dvd (by omega) hdvd
    have hv2 : 2 ≤ v := by have := hP.two_le; omega
    have h0 : P * v * P ^ 3 ≤ n := volume_ge ht hv hv2
    have h1 : P * (P + 1) * P ^ 3 ≤ P * v * P ^ 3 := by gcongr; omega
    have h2 : P * (P + 1) * P ^ 3 = P ^ 5 + P ^ 4 := by ring
    have h3 := pow_pos hP.pos 4
    omega
  rcases lt_trichotomy m m' with hlt | heq' | hgt
  · exact (big h' hx' hm0 hlt hmod).elim
  · exact heq'
  · exact (big h hx hm0' hgt hmod.symm).elim

/-- Removing an edge from a minimal box leaves a minimal box (restriction). -/
lemma isMinBox_of_cons {n k e : ℕ} {r : Multiset ℕ} (h : IsMinBox n (k + 1) (e ::ₘ r)) :
    IsMinBox r.prod k r := by
  obtain ⟨⟨hk, hpos, hprod⟩, hmin⟩ := h
  have he : 0 < e := hpos e (by simp)
  refine ⟨⟨by simpa using hk, fun y hy => hpos y (by simp [hy]), rfl⟩, fun t ⟨htk, htpos, htp⟩ => ?_⟩
  have hbox : IsBox n (k + 1) (e ::ₘ t) := by
    refine ⟨by simp [htk], ?_, by rw [Multiset.prod_cons, htp, ← hprod, Multiset.prod_cons]⟩
    intro y hy
    rcases Multiset.mem_cons.1 hy with rfl | hy
    · exact he
    · exact htpos y hy
  have := hmin _ hbox
  rw [hs_cons, hs_cons, htp] at this
  exact Nat.le_of_mul_le_mul_left (by omega) he

/-- Smith's three-dimensional search, as a hypothesis: below `B`, only `W` has two distinct
minimal 3-boxes. -/
def Search3 (B : ℕ) : Prop :=
  ∀ N < B, ∀ s₁ s₂, IsMinBox N 3 s₁ → IsMinBox N 3 s₂ → s₁ ≠ s₂ → N = W

/-- **Skip rule.** Assume Smith's search result below `10¹⁰`. If `W ∤ n` and a prime `P ∣ n`
has `n / P < 10¹⁰` and either `n < P⁴`, or `P ∥ n` and `n ≤ P⁵`, then `n` has at most one minimal
4-box. -/
theorem skip_rule (hS3 : Search3 (10 ^ 10)) {n P : ℕ} (hP : P.Prime) (hPn : P ∣ n)
    (hW : ¬ W ∣ n) (hsmall : n / P < 10 ^ 10)
    (hcase : n < P ^ 4 ∨ (¬ P ^ 2 ∣ n ∧ n ≤ P ^ 5)) :
    ∀ s₁ s₂, IsMinBox n 4 s₁ → IsMinBox n 4 s₂ → s₁ = s₂ := by
  intro s₁ s₂ h₁ h₂
  -- a common edge `e` divisible by `P`
  obtain ⟨x₁, hx₁, hPx₁⟩ := exists_edge_dvd h₁.1 hP hPn
  obtain ⟨x₂, hx₂, hPx₂⟩ := exists_edge_dvd h₂.1 hP hPn
  obtain ⟨e, he₁, he₂, hPe⟩ : ∃ e, e ∈ s₁ ∧ e ∈ s₂ ∧ P ∣ e := by
    rcases hcase with hlt | ⟨hsimple, hle⟩
    · have := edge_eq_of_lt_pow h₁ hP.pos hlt hx₁ hPx₁
      have := edge_eq_of_lt_pow h₂ hP.pos hlt hx₂ hPx₂
      subst x₁; subst x₂
      exact ⟨P, hx₁, hx₂, dvd_rfl⟩
    · obtain ⟨m, rfl⟩ := hPx₁
      obtain ⟨m', rfl⟩ := hPx₂
      have := simple_edges_eq hP hsimple hle h₁ h₂ hx₁ hx₂
      subst this
      exact ⟨P * m, hx₁, hx₂, dvd_mul_right P m⟩
  -- remove it from both boxes
  have e₁ : s₁ = e ::ₘ s₁.erase e := (Multiset.cons_erase he₁).symm
  have e₂ : s₂ = e ::ₘ s₂.erase e := (Multiset.cons_erase he₂).symm
  have m₁ := isMinBox_of_cons (k := 3) (e₁ ▸ h₁)
  have m₂ := isMinBox_of_cons (k := 3) (e₂ ▸ h₂)
  have hp₁ : e * (s₁.erase e).prod = n := by rw [← Multiset.prod_cons, ← e₁, h₁.1.2.2]
  have hp₂ : e * (s₂.erase e).prod = n := by rw [← Multiset.prod_cons, ← e₂, h₂.1.2.2]
  have he0 : 0 < e := h₁.1.2.1 e he₁
  have hsame : (s₁.erase e).prod = (s₂.erase e).prod :=
    Nat.eq_of_mul_eq_mul_left he0 (hp₁.trans hp₂.symm)
  rw [← hsame] at m₂
  by_contra hne
  have hne' : s₁.erase e ≠ s₂.erase e := fun h => hne (by rw [e₁, e₂, h])
  -- the common volume `n / e` is below `10¹⁰`
  have hPe' : P ≤ e := Nat.le_of_dvd he0 hPe
  have hN : (s₁.erase e).prod < 10 ^ 10 := by
    have : (s₁.erase e).prod = n / e := by rw [← hp₁, Nat.mul_div_cancel_left _ he0]
    rw [this]
    exact lt_of_le_of_lt (Nat.div_le_div_left hPe' hP.pos) hsmall
  have := hS3 _ hN _ _ m₁ m₂ hne'
  exact hW ⟨e, by rw [← hp₁, this, mul_comm]⟩

end IntegralBox4D
