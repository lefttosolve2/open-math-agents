import OMAStatements.S_arxiv_2406_08674
import Mathlib

open OMA.S_arxiv_2406_08674 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_08674.main := by
  intro V _ _ M ext
  have h : (∑ v, (internalDegree M v : ℝ)) = 2 * (M.card : ℝ) := by
    have : (∑ v, internalDegree M v) = 2 * M.card := by
      unfold internalDegree
      rw [Multiset.sum_count_eq_card (s := Finset.univ) (by simp)]
      simp; ring
    exact_mod_cast this
  simp only [Nat.cast_add, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, h]
  simp
  ring
