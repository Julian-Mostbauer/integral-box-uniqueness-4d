import IntegralBox4D.Pruning

/-!
# Prime powers have a unique minimal box

In a minimal `k`-box of `p ^ a` every edge is a power of `p`, and by the exchange lemma (with the
factor `p`) the exponents differ by at most one. A multiset of `k` exponents with sum `a` and
spread at most one is `(k - a % k)` copies of `a / k` and `a % k` copies of `a / k + 1`.
The search for Theorem 3 skips prime powers because of this lemma.
-/

namespace IntegralBox4D

/-- A multiset of naturals with spread at most one is determined by its size and sum. -/
lemma balanced_eq {k a : ℕ} {E : Multiset ℕ} (hk0 : 0 < k) (hk : Multiset.card E = k)
    (hsum : E.sum = a) (hbal : ∀ e ∈ E, ∀ f ∈ E, e ≤ f + 1) :
    E = Multiset.replicate (k - a % k) (a / k) + Multiset.replicate (a % k) (a / k + 1) := by
  have hne : E.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (hk ▸ hk0)
    exact ⟨x, Multiset.mem_toFinset.2 hx⟩
  obtain ⟨t, htE, htmin⟩ := E.toFinset.exists_min_image id hne
  rw [Multiset.mem_toFinset] at htE
  have hlow : ∀ e ∈ E, t ≤ e := fun e he => htmin e (Multiset.mem_toFinset.2 he)
  have hrange : ∀ e ∈ E, e = t ∨ e = t + 1 := by
    intro e he
    have := hlow e he; have := hbal e he t htE; omega
  -- `E` consists of `i` copies of `t` and `j` copies of `t + 1`
  set i := E.count t
  set j := E.count (t + 1)
  have hE : E = Multiset.replicate i t + Multiset.replicate j (t + 1) := by
    ext b
    rw [Multiset.count_add, Multiset.count_replicate, Multiset.count_replicate]
    by_cases hb1 : b = t
    · subst hb1; simp [i]
    by_cases hb2 : b = t + 1
    · subst hb2; simp [j]
    · rw [ite_eq_right (Ne.symm hb1), ite_eq_right (Ne.symm hb2)]
      exact Multiset.count_eq_zero.2 fun hb => (hrange b hb).elim hb1 hb2
  have hi : 1 ≤ i := Multiset.count_pos.2 htE
  have hcard : i + j = k := by rw [← hk, hE]; simp
  have hs : i * t + j * (t + 1) = a := by
    rw [← hsum, hE]; simp [Multiset.sum_replicate]
  -- hence `t = a / k` and `j = a % k`
  have hdm : a / k = t ∧ a % k = j :=
    (Nat.div_mod_unique hk0).2 ⟨by rw [← hcard, ← hs]; ring, by omega⟩
  rw [hE, hdm.1, hdm.2, show k - j = i by omega]

lemma prod_map_pow (p : ℕ) (E : Multiset ℕ) : (E.map (p ^ ·)).prod = p ^ E.sum := by
  induction E using Multiset.induction_on with
  | empty => simp
  | cons e E ih => simp [ih, pow_add]

/-- **Prime powers.** The minimal `k`-box of `p ^ a` is unique. -/
theorem prime_pow_unique {p a k : ℕ} (hp : p.Prime) (hk : 0 < k) {s₁ s₂ : Multiset ℕ}
    (h₁ : IsMinBox (p ^ a) k s₁) (h₂ : IsMinBox (p ^ a) k s₂) : s₁ = s₂ := by
  -- a minimal box of `p ^ a` is `E.map (p ^ ·)` for a balanced exponent multiset `E`
  have key : ∀ {s : Multiset ℕ}, IsMinBox (p ^ a) k s →
      s = (Multiset.replicate (k - a % k) (a / k) +
        Multiset.replicate (a % k) (a / k + 1)).map (p ^ ·) := by
    intro s h
    have hpow : ∀ x ∈ s, x = p ^ padicValNat p x := by
      intro x hx
      obtain ⟨e, -, rfl⟩ := (Nat.dvd_prime_pow hp).1 (h.1.2.2 ▸ Multiset.dvd_prod hx)
      have := Fact.mk hp
      rw [padicValNat.prime_pow]
    set E := s.map (padicValNat p)
    have hsE : s = E.map (p ^ ·) := by
      rw [Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id s]
      exact Multiset.map_congr rfl fun x hx => hpow x hx
    have hcard : Multiset.card E = k := by simp [E, h.1.1]
    have hsum : E.sum = a := by
      have := h.1.2.2
      rw [hsE, prod_map_pow] at this
      exact Nat.pow_right_injective hp.two_le this
    have hbal : ∀ e ∈ E, ∀ f ∈ E, e ≤ f + 1 := by
      intro e he f hf
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 he
      obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hf
      by_cases hxy : x = y
      · subst hxy; omega
      have hx' : x ∈ s.erase y := (Multiset.mem_erase_of_ne hxy).2 hx
      by_cases hx1 : padicValNat p x = 0
      · omega
      have hdvd : p ∣ x := by
        rw [hpow x hx]; exact dvd_pow_self p hx1
      have hle := exchange_of_mem h hy hx' hp.two_le hdvd
      rw [hpow x hx, hpow y hy, ← pow_succ] at hle
      exact (Nat.pow_le_pow_iff_right hp.one_lt).1 hle
    rw [hsE, balanced_eq hk hcard hsum hbal]
  rw [key h₁, key h₂]

end IntegralBox4D
