import OMAStatements.S_mo_377343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hr
  refine ⟨fun h => ?_, fun h => ?_, fun h hc => ?_, fun h hc => ?_⟩
  · have hnn : ∀ i ∈ Finset.univ, 0 ≤ (if 0 < c i then c i else 0) - c i * x i := by
      intro i _
      rcases hx i with h0 | h1
      · rw [h0, mul_zero, sub_zero]; split_ifs with hp
        · exact hp.le
        · exact le_refl _
      · rw [h1, mul_one]; split_ifs with hp
        · simp
        · simp only [zero_sub, neg_nonneg]; exact not_lt.mp hp
    have hz : ∑ i, ((if 0 < c i then c i else 0) - c i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hr, h, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    constructor
    · intro i hi
      have := hall i (Finset.mem_univ _)
      rw [if_pos hi] at this
      rcases hx i with h0 | h1
      · rw [h0, mul_zero, sub_zero] at this; exfalso; linarith
      · exact h1
    · intro i hi
      have := hall i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h0 | h1
      · exact h0
      · rw [h1, mul_one] at this; exfalso; linarith
  · have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i - (if c i < 0 then c i else 0) := by
      intro i _
      rcases hx i with h0 | h1
      · rw [h0, mul_zero, zero_sub]; split_ifs with hp
        · linarith
        · simp
      · rw [h1, mul_one]; split_ifs with hp
        · simp
        · simp only [sub_zero]; exact not_lt.mp hp
    have hz : ∑ i, (c i * x i - (if c i < 0 then c i else 0)) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_filter, hr, h, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    constructor
    · intro i hi
      have := hall i (Finset.mem_univ _)
      rw [if_pos hi] at this
      rcases hx i with h0 | h1
      · rw [h0, mul_zero, zero_sub] at this; exfalso; linarith
      · exact h1
    · intro i hi
      have := hall i (Finset.mem_univ _)
      rw [if_neg (by linarith)] at this
      rcases hx i with h0 | h1
      · exact h0
      · rw [h1, mul_one, sub_zero] at this; exfalso; linarith
  · intro i hi
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ c j * x j := by
      intro j _
      rcases hx j with h0 | h1
      · rw [h0, mul_zero]
      · rw [h1, mul_one]; exact hc j
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by rw [hr, h])
    have := hall i (Finset.mem_univ _)
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso; linarith
    · exact h0
  · intro i hi
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ -(c j * x j) := by
      intro j _
      rcases hx j with h0 | h1
      · rw [h0, mul_zero, neg_zero]
      · rw [h1, mul_one, neg_nonneg]; exact hc j
    have hz : ∑ j, -(c j * x j) = 0 := by rw [Finset.sum_neg_distrib, hr, h, neg_zero]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
    have := hall i (Finset.mem_univ _)
    rw [neg_eq_zero] at this
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso; linarith
    · exact h0
