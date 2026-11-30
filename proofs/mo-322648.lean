import OMAStatements.S_mo_322648
import Mathlib

open OMA.S_mo_322648

theorem OMA.solution : type_of% @OMA.S_mo_322648.main := by
  refine ⟨Real.contDiff_sin, Real.sin_periodic, ?_⟩
  rw [Real.sin_neg, Real.sin_pi_div_two]
  norm_num
