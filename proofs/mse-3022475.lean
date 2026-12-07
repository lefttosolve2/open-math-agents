import OMAStatements.S_mse_3022475
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3022475.main := by
  intro a b
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨a, b⟩ : ℂ) (by norm_num : 0 < 2)
  refine ⟨z.re, z.im, ?_, ?_⟩
  · have h := congrArg Complex.re hz
    simp [pow_two, Complex.mul_re] at h
    linear_combination h
  · have h := congrArg Complex.im hz
    simp [pow_two, Complex.mul_im] at h
    linear_combination h
