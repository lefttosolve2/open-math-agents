import OMAStatements.S_mo_280607
import Mathlib

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_280607.main := by
  intro n h
  have h1 : ((1 - X ^ 2) ^ n : Polynomial ℚ) = expand ℚ 2 ((1 - X) ^ n) := by
    simp [map_pow, map_sub]
  have h2 := congrArg (fun p : Polynomial ℚ => p.coeff 3) h
  simp only [h1, coeff_expand (by norm_num : 0 < 2)] at h2
  norm_num [coeff_X_pow, coeff_one] at h2
