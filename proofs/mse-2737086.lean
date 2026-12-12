import OMAStatements.S_mse_2737086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2737086.main := by
  intro a _
  have r2 : Real.exp (-2) < 1 := by
    first | (rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)) | exact Real.exp_lt_one (by norm_num) | exact Real.exp_lt_one.mpr (by norm_num)
  have r3 : ‖Real.exp (-3)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    first | (rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)) | exact Real.exp_lt_one (by norm_num) | exact Real.exp_lt_one.mpr (by norm_num)
  have h1 : Summable (fun n : ℕ => Real.exp (-2) ^ n) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le r2
  have h2 := summable_pow_mul_geometric_of_norm_lt_one 1 r3
  simp only [pow_one] at h2
  have e2 : ∀ n : ℕ, Real.exp (-2) ^ n = Real.exp n / Real.exp (3 * n) := by
    intro n
    rw [← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1
    ring
  have e3 : ∀ n : ℕ, Real.exp (-3) ^ n = 1 / Real.exp (3 * n) := by
    intro n
    rw [← Real.exp_nat_mul, one_div, ← Real.exp_neg]
    congr 1
    ring
  refine (h1.add (h2.mul_left a)).congr ?_
  intro n
  simp only [e2, e3]
  ring
