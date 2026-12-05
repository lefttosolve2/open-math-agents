import OMAStatements.S_mo_377343
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_377343.main := by
  intro n c x r hx hsum
  have hx01 : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    rcases hx i with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hr
    have hfil : ∑ i ∈ Finset.univ.filter (fun i => 0 < c i), c i
        = ∑ i, max (c i) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [max_eq_left h.le]
      · rw [max_eq_right (not_lt.1 h)]
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ max (c i) 0 - c i * x i := by
      intro i _
      rcases le_total (c i) 0 with h | h
      · rw [max_eq_right h]
        nlinarith [(hx01 i).1]
      · rw [max_eq_left h]
        nlinarith [(hx01 i).2]
    have hzero : ∑ i, (max (c i) 0 - c i * x i) = 0 := by
      rw [Finset.sum_sub_distrib, ← hfil, ← hr, hsum, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero
    constructor
    · intro i hi
      have h1 := hall i (Finset.mem_univ i)
      rw [max_eq_left hi.le] at h1
      rcases hx i with h | h
      · rw [h] at h1
        linarith
      · exact h
    · intro i hi
      have h1 := hall i (Finset.mem_univ i)
      rw [max_eq_right hi.le] at h1
      rcases hx i with h | h
      · exact h
      · rw [h] at h1
        linarith
  · intro hr
    have hfil : ∑ i ∈ Finset.univ.filter (fun i => c i < 0), c i
        = ∑ i, min (c i) 0 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [min_eq_left h.le]
      · rw [min_eq_right (not_lt.1 h)]
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ c i * x i - min (c i) 0 := by
      intro i _
      rcases le_total (c i) 0 with h | h
      · rw [min_eq_left h]
        nlinarith [(hx01 i).2]
      · rw [min_eq_right h]
        nlinarith [(hx01 i).1]
    have hzero : ∑ i, (c i * x i - min (c i) 0) = 0 := by
      rw [Finset.sum_sub_distrib, ← hfil, ← hr, hsum, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero
    constructor
    · intro i hi
      have h1 := hall i (Finset.mem_univ i)
      rw [min_eq_left hi.le] at h1
      rcases hx i with h | h
      · rw [h] at h1
        linarith
      · exact h
    · intro i hi
      have h1 := hall i (Finset.mem_univ i)
      rw [min_eq_right hi.le] at h1
      rcases hx i with h | h
      · exact h
      · rw [h] at h1
        linarith
  · intro hr hc i hi
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ c j * x j := fun j _ => mul_nonneg (hc j) (hx01 j).1
    have hzero : ∑ j, c j * x j = 0 := by rw [hsum, hr]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.1 h1 with h | h
    · linarith
    · exact h
  · intro hr hc i hi
    have hnn : ∀ j ∈ Finset.univ, 0 ≤ -(c j * x j) := fun j _ => by
      nlinarith [hc j, (hx01 j).1]
    have hzero : ∑ j, -(c j * x j) = 0 := by rw [Finset.sum_neg_distrib, hsum, hr, neg_zero]
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 hzero i (Finset.mem_univ i)
    rcases mul_eq_zero.1 (neg_eq_zero.1 h1) with h | h
    · linarith
    · exact h
