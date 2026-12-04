import OMAStatements.S_mse_3238377
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3238377.main := by
  intro x hx _
  have hr : Real.exp (-x) < 1 := by
    first | (rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)) | exact Real.exp_lt_one (by linarith) | exact Real.exp_lt_one.mpr (by linarith)
  have hr0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have e : ∀ n : ℕ, x * Real.exp (-((n : ℝ) + 1) * x) = (x * Real.exp (-x)) * Real.exp (-x) ^ n := by
    intro n
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 1
    congr 1
    ring
  simp_rw [e]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr0 hr]
  have hex : 1 < Real.exp x := by
    have := Real.add_one_lt_exp (ne_of_gt hx)
    linarith
  have h1 : Real.exp (-x) = 1 / Real.exp x := by rw [Real.exp_neg, one_div]
  rw [h1]
  have hne : Real.exp x - 1 ≠ 0 := by linarith
  have hne2 : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  field_simp
