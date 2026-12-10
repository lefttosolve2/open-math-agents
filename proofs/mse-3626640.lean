import OMAStatements.S_mse_3626640
import Mathlib

open OMA.S_mse_3626640 in
theorem OMA.solution : type_of% @OMA.S_mse_3626640.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num [Nat.coprime_iff_gcd_eq_one], by norm_num [Nat.coprime_iff_gcd_eq_one],
      by norm_num [Nat.coprime_iff_gcd_eq_one], by norm_num, by norm_num⟩
