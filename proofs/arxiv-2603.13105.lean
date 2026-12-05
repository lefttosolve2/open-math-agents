import OMAStatements.S_arxiv_2603_13105
import Mathlib

open Finset Finsupp MvPolynomial OMA.S_arxiv_2603_13105
open scoped Nat

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_13105.main := by
  classical
  intro V _ r f hr z
  by_cases hz : z = 0
  · subst z
    simp only [removalCoeff,zero_le,if_true,tsub_zero,coeff_sum_X_pow_of_fintype]
    rw [sum_fintype _ _ (by simp),if_pos hr.symm,
      Finsupp.multinomial_eq_of_support_subset (subset_univ _),Nat.multinomial,hr]
    rfl
  · unfold removalCoeff
    simp only [if_neg hz]
    split_ifs with h <;> try rfl
    rw [coeff_sum_X_pow_of_fintype]
    have hN : (f-z).sum (fun _ m => m) ≠ r := by
      rw [sum_fintype _ _ (by simp),hr]
      have hex : ∃ i, z i ≠ 0 := by
        by_contra! hzero
        apply hz
        ext i
        exact hzero i
      obtain ⟨i,hi⟩ := hex
      apply ne_of_lt
      apply sum_lt_sum
      · intro j _
        rw [Finsupp.tsub_apply]
        exact Nat.sub_le _ _
      · refine ⟨i,mem_univ i,?_⟩
        rw [Finsupp.tsub_apply]
        have hle : z i ≤ f i := h i
        omega
    simp [hN]
