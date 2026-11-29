import OMAStatements.S_mo_135078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_135078.main := by
  refine ⟨fun a ha T => ?_, fun T => ?_⟩
  · rw [integral_exp_mul_complex ha]
    simp
  · simp
