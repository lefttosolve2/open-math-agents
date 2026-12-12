import OMAStatements.S_mo_191601
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_191601.main := by
  intro n k hn
  refine ⟨(prod_cyclotomic_eq_geom_sum (Nat.succ_pos _) ℤ).symm, ?_, ?_⟩
  · intro m
    rw [finsetSum_coeff]
    exact Finset.sum_nonneg fun i _ => by rw [coeff_X_pow]; split_ifs <;> norm_num
  · intro z hz
    simp only [map_sum, map_pow, aeval_X]
    split_ifs with h
    · subst h; simp
    · have hz1 : z - 1 ≠ 0 := sub_ne_zero.mpr h
      have := geom_sum_mul z (k * n + 1)
      rw [pow_succ, pow_mul', hz, one_pow, one_mul] at this
      exact mul_right_cancel₀ hz1 (by rw [this, one_mul])
