import OMAStatements.S_mo_294173
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_294173.main := by
  intro m l hm hl
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : l / m ≤ Real.exp (l / m - 1) := by
    have := Real.add_one_le_exp (l / m - 1)
    linarith
  have h2 : (l / m) ^ m ≤ Real.exp (l - m) := by
    have h3 := pow_le_pow_left₀ (div_nonneg hl hm'.le) h1 m
    rw [← Real.exp_nat_mul] at h3
    have h4 : (m:ℝ) * (l / m - 1) = l - m := by
      rw [mul_sub, mul_div_cancel₀ l hm'.ne', mul_one]
    rwa [h4] at h3
  have h5 : l ^ m = (m:ℝ) ^ m * (l / m) ^ m := by
    rw [← mul_pow, mul_div_cancel₀ l hm'.ne']
  have h6 : Real.exp (-(m:ℝ)) = Real.exp (l - m) * Real.exp (-l) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h6, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  calc l ^ m = (m:ℝ) ^ m * (l / m) ^ m := h5
    _ ≤ (m:ℝ) ^ m * Real.exp (l - m) :=
      mul_le_mul_of_nonneg_left h2 (pow_nonneg hm'.le m)
