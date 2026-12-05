import OMAStatements.S_mo_57501
import Mathlib

open OMA.S_mo_57501

theorem OMA.solution : type_of% @OMA.S_mo_57501.main := by
  rintro ⟨q, h, _, e⟩
  simp only [one_mul] at e
  subst q
  have hr := congrArg (fun x : Quaternion ℚ => x.re) h
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] at hr
  norm_num [qi, qj] at hr
