import OMAStatements.S_mse_3034285
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3034285.main := by
  intro a b
  set z : ℂ := (a : ℂ) + b * Complex.I with hz
  have hre : z.re = a := by simp [hz]
  have him : z.im = b := by simp [hz]
  have h1 := Complex.abs_re_le_norm z
  have h2 := Complex.abs_im_le_norm z
  rw [hre] at h1
  rw [him] at h2
  linarith
