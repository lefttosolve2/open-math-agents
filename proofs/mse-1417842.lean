import OMAStatements.S_mse_1417842
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1417842.main := by
  rintro ⟨f, hf⟩
  have h1 : f Complex.I = Complex.I * f 1 := by
    rw [← smul_eq_mul, ← map_smul f, smul_eq_mul, mul_one]
  rw [hf, hf, map_one, mul_one, Complex.conj_I] at h1
  have h2 := congrArg Complex.im h1
  norm_num at h2
