import OMAStatements.S_mo_275306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro alpha N ha0 ha1 hN
  have hne1 : (1 : ℝ) - alpha ≠ 0 := by
    intro h
    linarith
  have hne2 : (2 : ℝ) - alpha ≠ 0 := by
    intro h
    linarith
  have h1 : (∫ x in (0 : ℝ)..N, x ^ (-alpha)) = N ^ (1 - alpha) / (1 - alpha) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have e : -alpha + 1 = 1 - alpha := by ring
    rw [e, Real.zero_rpow hne1, sub_zero]
  have h2 : (∫ x in (0 : ℝ)..N, x ^ (1 - alpha)) = N ^ (2 - alpha) / (2 - alpha) := by
    rw [integral_rpow (Or.inl (by linarith))]
    have e : 1 - alpha + 1 = 2 - alpha := by ring
    rw [e, Real.zero_rpow hne2, sub_zero]
  have h3 : N ^ (2 - alpha) = N * N ^ (1 - alpha) := by
    have e : (2 : ℝ) - alpha = 1 + (1 - alpha) := by ring
    rw [e, Real.rpow_add hN, Real.rpow_one]
  rw [h1, h2, h3]
  field_simp
  ring
