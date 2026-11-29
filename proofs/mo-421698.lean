import OMAStatements.S_mo_421698
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_421698.main := by
  have h3 : (3 : (ZMod 3)[X]) = 0 := by
    exact_mod_cast CharP.cast_eq_zero (ZMod 3)[X] 3
  refine ⟨by ring, ?_, ?_⟩
  · linear_combination (-X) * h3
  · linear_combination (-X + 1) * h3
