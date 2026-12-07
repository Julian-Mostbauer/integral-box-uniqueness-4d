import IntegralBox4D.Basic
import IntegralBox4D.Lift

/-!
# From multiset boxes to the Formal Conjectures statement

A side tuple `d : SideTuple n k` has the edge multiset `vals d`, with the same half-surface; and a
`k`-box `s` (a multiset) of volume `n > 0` has the sorted side tuple `toTuple s`. Through these,
two distinct minimal multiset boxes give two distinct `IsMinimizer` tuples. With Theorem 1 this
gives the negation of `minimum_surface_box_unique` in every dimension `k ≥ 3`.
-/

namespace IntegralBox4D

open IntegralBoxUniqueness

/-- The edge multiset of a side tuple. -/
def vals {n k : ℕ} (d : SideTuple n k) : Multiset ℕ := Finset.univ.val.map fun i => (d i : ℕ)

lemma card_vals {n k : ℕ} (d : SideTuple n k) : Multiset.card (vals d) = k := by
  simp [vals]

lemma prod_vals {n k : ℕ} (d : SideTuple n k) : (vals d).prod = ∏ i, (d i : ℕ) := by
  simp [vals, Finset.prod_eq_multiset_prod]

lemma hs_vals {n k : ℕ} (d : SideTuple n k) : hs (vals d) = halfSurfaceArea d := by
  unfold hs vals halfSurfaceArea
  rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
  congr 1
  apply Multiset.map_congr rfl
  intro i hi
  rw [Function.comp_apply, ← Multiset.map_erase_of_mem _ _ hi, Finset.prod_eq_multiset_prod,
    Finset.erase_val]

lemma isBox_vals {n k : ℕ} {d : SideTuple n k} (hd : IsAdmissible d) : IsBox n k (vals d) := by
  obtain ⟨hpos, -, hprod⟩ := hd
  refine ⟨card_vals d, ?_, by rw [prod_vals, hprod]⟩
  intro x hx
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
  exact hpos i

lemma length_sort_eq {k : ℕ} {s : Multiset ℕ} (hk : Multiset.card s = k) :
    k = (s.sort).length := by
  rw [Multiset.length_sort, hk]

/-- The sorted side tuple of a multiset box. -/
def toTuple {n k : ℕ} (s : Multiset ℕ) (hk : Multiset.card s = k) (hle : ∀ x ∈ s, x ≤ n) :
    SideTuple n k :=
  fun i => ⟨(s.sort).get (Fin.cast (length_sort_eq hk) i),
    Nat.lt_succ_of_le (hle _ ((Multiset.mem_sort _).1 (List.get_mem _ _)))⟩

lemma vals_toTuple {n k : ℕ} (s : Multiset ℕ) (hk : Multiset.card s = k)
    (hle : ∀ x ∈ s, x ≤ n) : vals (toTuple s hk hle) = s := by
  unfold vals toTuple
  have h := Multiset.map_univ_val_equiv (finCongr (length_sort_eq hk))
  calc (Finset.univ.val.map fun i : Fin k => (s.sort).get (Fin.cast (length_sort_eq hk) i))
      = ((Finset.univ.val.map (finCongr (length_sort_eq hk))).map (s.sort).get) := by
        rw [Multiset.map_map]; rfl
    _ = (Finset.univ.val.map (s.sort).get) := by rw [h]
    _ = s := by rw [Fin.univ_val_map, List.ofFn_get, Multiset.sort_eq]

lemma isAdmissible_toTuple {n k : ℕ} {s : Multiset ℕ} (hs : IsBox n k s)
    (hle : ∀ x ∈ s, x ≤ n) : IsAdmissible (toTuple s hs.1 hle) := by
  obtain ⟨hk, hpos, hprod⟩ := hs
  refine ⟨fun i => hpos _ ((Multiset.mem_sort _).1 (List.get_mem _ _)), ?_, ?_⟩
  · intro i j hij
    show (s.sort).get _ ≤ (s.sort).get _
    rcases eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact List.pairwise_iff_get.1 (Multiset.pairwise_sort s _) _ _ h
  · rw [← prod_vals, vals_toTuple, hprod]

lemma halfSurfaceArea_toTuple {n k : ℕ} (s : Multiset ℕ) (hk : Multiset.card s = k)
    (hle : ∀ x ∈ s, x ≤ n) : halfSurfaceArea (toTuple s hk hle) = hs s := by
  rw [← hs_vals, vals_toTuple]

lemma le_of_isBox {n k : ℕ} {s : Multiset ℕ} (hn : 0 < n) (hs : IsBox n k s) :
    ∀ x ∈ s, x ≤ n := fun _ hx =>
  Nat.le_of_dvd hn (hs.2.2 ▸ Multiset.dvd_prod hx)

lemma isMinimizer_toTuple {n k : ℕ} {s : Multiset ℕ} (hn : 0 < n) (h : IsMinBox n k s) :
    IsMinimizer (toTuple s h.1.1 (le_of_isBox hn h.1)) := by
  refine ⟨isAdmissible_toTuple h.1 _, fun e he => ?_⟩
  rw [halfSurfaceArea_toTuple, ← hs_vals]
  exact h.2 _ (isBox_vals he)

/-- Two distinct minimal multiset boxes contradict uniqueness. -/
theorem not_unique_of_tie {n k : ℕ} {s₁ s₂ : Multiset ℕ} (hn : 0 < n) (hne : s₁ ≠ s₂)
    (h₁ : IsMinBox n k s₁) (h₂ : IsMinBox n k s₂) : ¬ ∃! d : SideTuple n k, IsMinimizer d := by
  rintro ⟨d, -, hu⟩
  have e₁ := hu _ (isMinimizer_toTuple hn h₁)
  have e₂ := hu _ (isMinimizer_toTuple hn h₂)
  apply hne
  rw [← vals_toTuple s₁ h₁.1.1 (le_of_isBox hn h₁.1), ← vals_toTuple s₂ h₂.1.1
    (le_of_isBox hn h₂.1), e₁, e₂]

lemma pos_of_isMinBox {n k : ℕ} {s : Multiset ℕ} (h : IsMinBox n k s) : 0 < n := by
  rw [← h.1.2.2]; exact Multiset.prod_pos h.1.2.1

/-- **Theorem 1, in the Formal Conjectures formulation.** Uniqueness of the minimal-surface box
fails in every dimension `k ≥ 3`. -/
theorem not_minimum_surface_box_unique_of_three_le (k : ℕ) (hk : 3 ≤ k) :
    ¬ ∀ n : ℕ, 1 ≤ n → ∃! d : SideTuple n k, IsMinimizer d := by
  obtain ⟨n, hn, s₁, s₂, hne, h₁, h₂⟩ := ties_every_dim k hk
  exact fun h => not_unique_of_tie hn hne h₁ h₂ (h n hn)

/-- **Theorem 1 (b), in the Formal Conjectures formulation.** In every dimension `k ≥ 4`,
uniqueness fails for arbitrarily large volumes. -/
theorem exists_large_not_unique (k : ℕ) (hk : 4 ≤ k) (M : ℕ) :
    ∃ n, M ≤ n ∧ ¬ ∃! d : SideTuple n k, IsMinimizer d := by
  obtain ⟨n, hM, s₁, s₂, hne, h₁, h₂⟩ := ties_infinite k hk M
  exact ⟨n, hM, not_unique_of_tie (pos_of_isMinBox h₁) hne h₁ h₂⟩

end IntegralBox4D
