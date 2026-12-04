import OMAStatements.S_mo_243301
import Mathlib

open Complex

theorem OMA.solution : type_of% @OMA.S_mo_243301.main := by
  intro lambda u₀
  constructor
  · simp
  constructor
  · intro t
    have h := ((((hasDerivAt_id (t : ℂ)).const_mul (I * (lambda : ℂ))).cexp).mul_const u₀).comp_ofReal
    field_simp
    grind
  · intro t
    rw [norm_mul, Complex.norm_exp]
    simp
