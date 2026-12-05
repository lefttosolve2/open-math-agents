import OMAStatements.S_mse_428748
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_428748.main := by
  intro x y z h1 _ h
  obtain ⟨h2, h3⟩ := h
  have px := Real.sin_sq_add_cos_sq x
  have py := Real.sin_sq_add_cos_sq y
  have pz := Real.sin_sq_add_cos_sq z
  have hs : Real.sin x + Real.sin z = 2 * Real.sin y := by linarith
  have hc : Real.cos x + Real.cos z = 2 * Real.cos y := by linarith
  have h4 : (Real.sin x - Real.sin z) ^ 2 + (Real.cos x - Real.cos z) ^ 2 = 0 := by
    linear_combination 2 * px + 2 * pz - 4 * py - (Real.sin x + Real.sin z + 2 * Real.sin y) * hs -
      (Real.cos x + Real.cos z + 2 * Real.cos y) * hc
  have h5 : (Real.cos x - Real.cos z) ^ 2 = 0 := by
    nlinarith [sq_nonneg (Real.sin x - Real.sin z), sq_nonneg (Real.cos x - Real.cos z)]
  have h6 : Real.cos x - Real.cos z = 0 := (pow_eq_zero_iff two_ne_zero).mp h5
  linarith
