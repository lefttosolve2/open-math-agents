import OMAStatements.S_mo_262560
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_262560.main := by
  intro A B hA hB
  refine ⟨fun t => Complex.exp ((((1 - t) * Complex.arg A + t * Complex.arg B : ℝ) : ℂ) * Complex.I),
    ?_, ?_, ?_, ?_⟩
  · fun_prop
  · have h := Complex.norm_mul_exp_arg_mul_I A
    rw [hA] at h
    simpa using h
  · have h := Complex.norm_mul_exp_arg_mul_I B
    rw [hB] at h
    simpa using h
  · intro t
    exact Complex.norm_exp_ofReal_mul_I _
