import OMAStatements.S_mo_191601
import Mathlib
open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_191601.main := by
  intro n k hn
  refine ⟨(prod_cyclotomic_eq_geom_sum (Nat.succ_pos _) ℤ).symm, fun m => ?_, fun z hz => ?_⟩
  · rw [finsetSum_coeff]
    exact Finset.sum_nonneg fun i _ => by
      rw [coeff_X_pow]; split_ifs <;> norm_num
  · simp only [map_sum, map_pow, aeval_X]
    split_ifs with h1
    · subst h1; simp
    · have hsum : ∑ i ∈ Finset.range (k * n), z ^ i = 0 := by
        have h2 : z - 1 ≠ 0 := sub_ne_zero.mpr h1
        have := geom_sum_mul z (k * n)
        rw [pow_mul', hz, one_pow, sub_self] at this
        exact (mul_eq_zero.mp this).resolve_right h2
      rw [Finset.sum_range_succ, hsum, pow_mul', hz, one_pow, zero_add]
