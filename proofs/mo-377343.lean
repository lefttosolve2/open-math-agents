import OMAStatements.S_mo_377343

namespace OMA.P_mo_377343

theorem solution : ∀ (n : ℕ) (c : Fin n → ℚ) (x : Fin n → ℚ) (r : ℚ),
    (∀ i, x i = 0 ∨ x i = 1) → ∑ i, c i * x i = r →
    (r = ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i →
      (∀ i, 0 < c i → x i = 1) ∧ (∀ i, c i < 0 → x i = 0)) ∧
    (r = ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i →
      (∀ i, c i < 0 → x i = 1) ∧ (∀ i, 0 < c i → x i = 0)) ∧
    (r = 0 → (∀ i, 0 ≤ c i) → ∀ i, 0 < c i → x i = 0) ∧
    (r = 0 → (∀ i, c i ≤ 0) → ∀ i, c i < 0 → x i = 0) := by
  intro n c x r hx hr
  have hterm_le_pos : ∀ i : Fin n, c i * x i ≤ if 0 < c i then c i else 0 := by
    intro i
    rcases hx i with h0 | h1
    · rw [h0, mul_zero]; split_ifs <;> linarith
    · rw [h1, mul_one]; split_ifs <;> linarith
  have hterm_ge_neg : ∀ i : Fin n, (if c i < 0 then c i else 0) ≤ c i * x i := by
    intro i
    rcases hx i with h0 | h1
    · rw [h0, mul_zero]; split_ifs <;> linarith
    · rw [h1, mul_one]; split_ifs <;> linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hpos
    have hsum_eq : ∑ i : Fin n, c i * x i = ∑ i : Fin n, (if 0 < c i then c i else 0) := by
      rw [hr, hpos, Finset.sum_filter]
    have hpoint : ∀ i : Fin n, c i * x i = if 0 < c i then c i else 0 := by
      intro i
      have hge := Finset.sum_eq_sum_iff_of_le (fun j _ => hterm_le_pos j) |>.mp hsum_eq
      exact hge i (Finset.mem_univ i)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := hpoint i; rw [if_pos hi] at this
      rcases hx i with h0 | h1
      · rw [h0, mul_zero] at this; linarith
      · exact h1
    · have := hpoint i; rw [if_neg (not_lt.mpr (le_of_lt hi))] at this
      rcases hx i with h0 | h1
      · exact h0
      · rw [h1, mul_one] at this; linarith
  · intro hneg
    have hsum_eq : ∑ i : Fin n, (if c i < 0 then c i else 0) = ∑ i : Fin n, c i * x i := by
      rw [hr, hneg, Finset.sum_filter]
    have hpoint : ∀ i : Fin n, (if c i < 0 then c i else 0) = c i * x i := by
      intro i
      have hge := Finset.sum_eq_sum_iff_of_le (fun j _ => hterm_ge_neg j) |>.mp hsum_eq
      exact hge i (Finset.mem_univ i)
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := hpoint i; rw [if_pos hi] at this
      rcases hx i with h0 | h1
      · rw [h0, mul_zero] at this; linarith
      · exact h1
    · have := hpoint i; rw [if_neg (not_lt.mpr (le_of_lt hi))] at this
      rcases hx i with h0 | h1
      · exact h0
      · rw [h1, mul_one] at this; linarith
  · intro hr0 hnonneg i hi
    have hterm0 : ∀ j : Fin n, 0 ≤ c j * x j := fun j => by
      rcases hx j with h0 | h1
      · rw [h0, mul_zero]
      · rw [h1, mul_one]; exact hnonneg j
    have hsum0 : ∑ j : Fin n, c j * x j = 0 := hr.trans hr0
    have hzero : c i * x i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm0 j)).mp hsum0 i (Finset.mem_univ i)
    rcases hx i with h0 | h1
    · exact h0
    · rw [h1, mul_one] at hzero; linarith
  · intro hr0 hnonpos i hi
    have hterm0 : ∀ j : Fin n, 0 ≤ -(c j * x j) := fun j => by
      rcases hx j with h0 | h1
      · rw [h0, mul_zero, neg_zero]
      · rw [h1, mul_one]; linarith [hnonpos j]
    have hsum0 : ∑ j : Fin n, -(c j * x j) = 0 := by
      rw [Finset.sum_neg_distrib, hr, hr0, neg_zero]
    have hzero : -(c i * x i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm0 j)).mp hsum0 i (Finset.mem_univ i)
    rcases hx i with h0 | h1
    · exact h0
    · rw [h1, mul_one] at hzero; linarith

end OMA.P_mo_377343

theorem OMA.solution : type_of% @OMA.S_mo_377343.main :=
  OMA.P_mo_377343.solution
