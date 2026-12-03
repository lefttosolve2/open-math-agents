import OMAStatements.S_mo_260021
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_260021.main := by
  intro g a r hg
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [← Real.exp_add]
  congr 1
  have hgne : g ≠ 0 := hg.ne'
  field_simp [hgne]
  ring
