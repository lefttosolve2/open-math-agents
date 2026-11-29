import OMAReductions.R_Erdos839_erdos_839_parts_i_R1
import Mathlib

open Filter in
open scoped ENNReal in
theorem OMA.solution : OMA.R_Erdos839_erdos_839_parts_i_R1.H1 := by
  intro h a ha hmono hfree
  have hS : ∀ n, (∑ l ∈ Finset.range (n + 1), a l) - ∑ l ∈ Finset.range n, a l = a n := by
    intro n
    rw [Finset.sum_range_succ]
    omega
  have hI : ∀ j k : ℕ, j ≤ k →
      (∑ l ∈ Finset.range (k + 1), a l) - ∑ l ∈ Finset.range j, a l
        = ∑ l ∈ Finset.Icc j k, a l := by
    intro j k hjk
    have h1 : Finset.Icc j k = Finset.Ico j (k + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_Ico]
      omega
    have h2 := Finset.sum_range_add_sum_Ico a (show j ≤ k + 1 by omega)
    rw [h1]
    omega
  have key : ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧ M * n < a n := by
    have h3 := h (fun n => ∑ l ∈ Finset.range n, a l) (by simp)
      (by simpa using ha 0)
      (by
        intro n
        show (∑ l ∈ Finset.range (n + 1), a l) - ∑ l ∈ Finset.range n, a l
          < (∑ l ∈ Finset.range (n + 1 + 1), a l) - ∑ l ∈ Finset.range (n + 1), a l
        rw [hS n, hS (n + 1)]
        exact hmono (Nat.lt_succ_self n))
      (by
        intro i j k hjk hki
        show (∑ l ∈ Finset.range (i + 1), a l) - ∑ l ∈ Finset.range i, a l
          ≠ (∑ l ∈ Finset.range (k + 1), a l) - ∑ l ∈ Finset.range j, a l
        rw [hS i, hI j k hjk]
        exact hfree i j k hjk hki)
    intro M N
    obtain ⟨n, hn, hlt⟩ := h3 M N
    refine ⟨n, hn, ?_⟩
    have h4 : (∑ l ∈ Finset.range (n + 1), a l) - ∑ l ∈ Finset.range n, a l = a n := hS n
    rw [← h4]
    exact hlt
  apply ENNReal.eq_top_of_forall_nnreal_le
  intro r
  obtain ⟨M, hM⟩ := exists_nat_gt r
  apply le_limsup_of_frequently_le'
  rw [Filter.frequently_atTop]
  intro N
  obtain ⟨n, hn, hlt⟩ := key M (N + 1)
  refine ⟨n, by omega, ?_⟩
  have hn0 : (n : ℝ≥0∞) ≠ 0 := by
    have : n ≠ 0 := by omega
    exact_mod_cast this
  rw [ENNReal.le_div_iff_mul_le (Or.inl hn0) (Or.inl (ENNReal.natCast_ne_top n))]
  have h5 : (r : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by exact_mod_cast hM.le
  have h6 : (M : ℝ≥0∞) * (n : ℝ≥0∞) ≤ (a n : ℝ≥0∞) := by exact_mod_cast hlt.le
  exact le_trans (mul_le_mul_left h5 _) h6
