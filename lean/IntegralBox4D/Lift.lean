import IntegralBox4D.Three

/-!
# Theorem 1: lifting ties to higher dimensions

We work with boxes as multisets of edges. If `N` has two distinct minimal `k`-boxes and `q > N` is
prime, then adding an edge `q` gives two distinct minimal `(k+1)`-boxes of `q N`. Starting from
Smith's tie `W` in dimension 3, this gives ties in every dimension `k ≥ 3`, at arbitrarily large
volumes.

All arguments use integer half-surfaces `hs s = ∑_{x ∈ s} ∏ (s \ {x})`; for a box of volume `n`,
`hs s = n · ∑ 1/x`.
-/

namespace IntegralBox4D

/-- Half the surface of a box given by the multiset of its edges. -/
def hs (s : Multiset ℕ) : ℕ := (s.map fun x => (s.erase x).prod).sum

/-- `s` is a `k`-box of volume `n`: `k` positive edges with product `n`. -/
def IsBox (n k : ℕ) (s : Multiset ℕ) : Prop :=
  Multiset.card s = k ∧ (∀ x ∈ s, 0 < x) ∧ s.prod = n

/-- `s` is a `k`-box of volume `n` of minimal surface. -/
def IsMinBox (n k : ℕ) (s : Multiset ℕ) : Prop :=
  IsBox n k s ∧ ∀ t, IsBox n k t → hs s ≤ hs t

@[simp] lemma hs_zero : hs 0 = 0 := rfl

lemma hs_cons (a : ℕ) (s : Multiset ℕ) : hs (a ::ₘ s) = s.prod + a * hs s := by
  unfold hs
  rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head, ← Multiset.sum_map_mul_left]
  congr 2
  apply Multiset.map_congr rfl
  intro x hx
  by_cases hxa : x = a
  · subst hxa
    rw [Multiset.erase_cons_head, Multiset.prod_erase hx]
  · rw [Multiset.erase_cons_tail_of_mem hx, Multiset.prod_cons]

lemma hs_singleton (z : ℕ) : hs {z} = 1 := by
  rw [← Multiset.cons_zero, hs_cons]; simp

lemma hs_three (x y z : ℕ) : hs {x, y, z} = x * y + y * z + z * x := by
  simp only [Multiset.insert_eq_cons, hs_cons, hs_singleton, Multiset.prod_cons,
    Multiset.prod_singleton]
  ring

/-- Multiplying one edge of a box by `m ≥ 2` makes the half-surface less than `m` times as big. -/
lemma hs_scale_lt {c m : ℕ} {r : Multiset ℕ} (hm : 2 ≤ m) (hr : ∀ x ∈ r, 0 < x) :
    hs (m * c ::ₘ r) < m * hs (c ::ₘ r) := by
  rw [hs_cons, hs_cons]
  have : 0 < r.prod := Multiset.prod_pos hr
  nlinarith

/-- **Lifting.** If `b` is a minimal `k`-box of `N` (`k ≥ 1`) and `q > N` is prime, then
`q ::ₘ b` is a minimal `(k + 1)`-box of `q N`. -/
theorem lift {N k q : ℕ} {b : Multiset ℕ} (hk : 1 ≤ k) (hq : q.Prime) (hqN : N < q)
    (hb : IsMinBox N k b) : IsMinBox (q * N) (k + 1) (q ::ₘ b) := by
  obtain ⟨⟨hbk, hbpos, hbN⟩, hbmin⟩ := hb
  refine ⟨⟨by simp [hbk], ?_, by simp [hbN]⟩, ?_⟩
  · intro x hx
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact hq.pos
    · exact hbpos x hx
  intro t ⟨htk, htpos, htN⟩
  -- the edge of `t` divisible by `q`
  obtain ⟨x, hxt, hqx⟩ := (Nat.prime_iff.1 hq).exists_mem_multiset_dvd (by rw [htN]; simp)
  obtain ⟨m, rfl⟩ := hqx
  set r := t.erase (q * m) with hr
  have ht : t = q * m ::ₘ r := (Multiset.cons_erase hxt).symm
  have hrk : Multiset.card r = k := by
    have := congrArg Multiset.card ht; simp at this; omega
  have hrpos : ∀ x ∈ r, 0 < x := fun x hx => htpos x (ht ▸ Multiset.mem_cons_of_mem hx)
  have hmr : m * r.prod = N := by
    have := htN; rw [ht, Multiset.prod_cons] at this
    have hq0 : 0 < q := hq.pos
    apply Nat.eq_of_mul_eq_mul_left hq0; rw [← this]; ring
  have hm0 : 0 < m := by
    have := htpos _ hxt; exact Nat.pos_of_mul_pos_left this
  rw [ht, hs_cons, hs_cons, hbN]
  rcases Nat.lt_or_ge m 2 with hm | hm
  · -- `m = 1`: the other edges form a `k`-box of `N`
    have hm1 : m = 1 := by omega
    subst hm1
    have hrN : r.prod = N := by simpa using hmr
    have := hbmin r ⟨hrk, hrpos, hrN⟩
    rw [hrN]; nlinarith
  · -- `m ≥ 2`: scale one edge of `r` by `m` to get a `k`-box of `N` with smaller surface
    obtain ⟨c, hc⟩ : ∃ c, c ∈ r := Multiset.card_pos_iff_exists_mem.1 (by omega)
    set r' := r.erase c
    have hr' : r = c ::ₘ r' := (Multiset.cons_erase hc).symm
    have hr'pos : ∀ x ∈ r', 0 < x := fun x hx => hrpos x (hr' ▸ Multiset.mem_cons_of_mem hx)
    have hcpos : 0 < c := hrpos c hc
    have hbox : IsBox N k (m * c ::ₘ r') := by
      refine ⟨by rw [Multiset.card_cons]; have := congrArg Multiset.card hr'; simp at this; omega,
        ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact Nat.mul_pos hm0 hcpos
        · exact hr'pos x hx
      · rw [Multiset.prod_cons, ← hmr, hr', Multiset.prod_cons]; ring
    have h1 := hbmin _ hbox
    have h2 := hs_scale_lt (c := c) hm hr'pos
    rw [← hr'] at h2
    -- `m · hs r ≥ hs b + 1`, hence `q m hs r ≥ q hs b + q > q hs b + N`
    have h3 : hs b + 1 ≤ m * hs r := by omega
    have h4 : q * (hs b + 1) ≤ q * (m * hs r) := Nat.mul_le_mul_left q h3
    nlinarith

/-- Smith's two minimal 3-boxes of `W`. -/
def smithA : Multiset ℕ := {1183, 1617, 1690}

/-- Smith's two minimal 3-boxes of `W`. -/
def smithB : Multiset ℕ := {1274, 1365, 1859}

lemma isBox_smithA : IsBox W 3 smithA := by
  refine ⟨rfl, by decide, by decide⟩

lemma isBox_smithB : IsBox W 3 smithB := by
  refine ⟨rfl, by decide, by decide⟩

/-- Every 3-box of `W` has half-surface at least `6644911` (Smith's bound, unsorted form). -/
lemma three_bound_box {t : Multiset ℕ} (ht : IsBox W 3 t) : 6644911 ≤ hs t := by
  obtain ⟨htk, -, htW⟩ := ht
  obtain ⟨x, y, z, rfl⟩ := Multiset.card_eq_three.1 htk
  rw [hs_three]
  simp only [Multiset.insert_eq_cons, Multiset.prod_cons, Multiset.prod_singleton] at htW
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | have := (three_bound h1 h2 (by rw [← htW]; ring)).1; linarith
    | have := (three_bound h1 h3 (by rw [← htW]; ring)).1; linarith
    | have := (three_bound h2 h1 (by rw [← htW]; ring)).1; linarith
    | have := (three_bound h2 h3 (by rw [← htW]; ring)).1; linarith
    | have := (three_bound h3 h1 (by rw [← htW]; ring)).1; linarith
    | have := (three_bound h3 h2 (by rw [← htW]; ring)).1; linarith

lemma isMinBox_smithA : IsMinBox W 3 smithA :=
  ⟨isBox_smithA, fun _ ht => (show hs smithA = 6644911 by decide) ▸ three_bound_box ht⟩

lemma isMinBox_smithB : IsMinBox W 3 smithB :=
  ⟨isBox_smithB, fun _ ht => (show hs smithB = 6644911 by decide) ▸ three_bound_box ht⟩

lemma smithA_ne_smithB : smithA ≠ smithB := by decide

/-- **Theorem 1 (a).** For every `k ≥ 3` some volume has two distinct minimal `k`-boxes. -/
theorem ties_every_dim (k : ℕ) (hk : 3 ≤ k) :
    ∃ n, 0 < n ∧ ∃ s₁ s₂, s₁ ≠ s₂ ∧ IsMinBox n k s₁ ∧ IsMinBox n k s₂ := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨W, by decide, smithA, smithB, smithA_ne_smithB, isMinBox_smithA, isMinBox_smithB⟩
  | succ k hk ih =>
    obtain ⟨N, hN, s₁, s₂, hne, h₁, h₂⟩ := ih
    obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (N + 1)
    exact ⟨q * N, Nat.mul_pos hq.pos hN, q ::ₘ s₁, q ::ₘ s₂,
      fun h => hne ((Multiset.cons_inj_right q).1 h), lift (by omega) hq (by omega) h₁,
      lift (by omega) hq (by omega) h₂⟩

/-- **Theorem 1 (b).** For every `k ≥ 4` there are arbitrarily large volumes with two distinct
minimal `k`-boxes. (In dimension 3 only Smith's `W` is known.) -/
theorem ties_infinite (k : ℕ) (hk : 4 ≤ k) (M : ℕ) :
    ∃ n, M ≤ n ∧ ∃ s₁ s₂, s₁ ≠ s₂ ∧ IsMinBox n k s₁ ∧ IsMinBox n k s₂ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨N, hN, s₁, s₂, hne, h₁, h₂⟩ := ties_every_dim j (by omega)
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (N + M + 1)
  refine ⟨q * N, ?_, q ::ₘ s₁, q ::ₘ s₂, fun h => hne ((Multiset.cons_inj_right q).1 h),
    lift (by omega) hq (by omega) h₁, lift (by omega) hq (by omega) h₂⟩
  nlinarith

end IntegralBox4D
