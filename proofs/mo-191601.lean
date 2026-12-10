import OMAStatements.S_mo_191601
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_191601.main := by
  intro n k hn
  refine ⟨(prod_cyclotomic_eq_geom_sum (by omega) ℤ).symm, ?_, ?_⟩
  · intro m
    rw [finset_sum_coeff]
    apply Finset.sum_nonneg
    intro i _
    rw [coeff_X_pow]
    split_ifs <;> norm_num
  · intro z hz
    simp only [map_sum, map_pow, aeval_X]
    split_ifs with h1
    · subst h1
      simp
    · rw [geom_sum_eq h1, pow_succ, pow_mul', hz, one_pow, one_mul,
        div_self (sub_ne_zero.2 h1)]
