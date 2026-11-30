import OMAStatements.S_mo_294173
import Mathlib

open OMA.S_mo_294173

theorem OMA.solution : type_of% @OMA.S_mo_294173.main := by
  intro m l hm hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h1 : l / m ≤ Real.exp (l / m - 1) := by linarith [Real.add_one_le_exp (l / m - 1)]
  have h2 : (l / m) ^ m ≤ Real.exp (l / m - 1) ^ m := pow_le_pow_left₀ (by positivity) h1 m
  have h3 : Real.exp (l / m - 1) ^ m = Real.exp (l - m) := by
    rw [← Real.exp_nat_mul]
    congr 1
    field_simp
  rw [h3, div_pow, div_le_iff₀ (by positivity)] at h2
  calc l ^ m * Real.exp (-l) ≤ Real.exp (l - m) * (m : ℝ) ^ m * Real.exp (-l) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (m : ℝ) ^ m * Real.exp (-(m : ℝ)) := by
        rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]
        congr 2
        ring
