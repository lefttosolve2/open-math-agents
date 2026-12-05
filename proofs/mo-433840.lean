import OMAStatements.S_mo_433840
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_433840.main := by
  constructor
  · norm_num
  · intro b hb h
    have h' : b * star b = (-1 : ℂ) := by
      field_simp [hb] at h
      grind
    have hr := congrArg Complex.re h'
    simp [Complex.mul_re] at hr
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]
