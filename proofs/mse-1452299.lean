import OMAStatements.S_mse_1452299
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1452299.main := by
  have e : ∀ x : ℝ, x - Real.log (Real.cosh x) = Real.log 2 - Real.log (1 + Real.exp (-(2 * x))) := by
    intro x
    have h : Real.cosh x = Real.exp x * (1 + Real.exp (-(2 * x))) / 2 := by
      rw [Real.cosh_eq, mul_add, mul_one, ← Real.exp_add, show x + -(2 * x) = -x by ring]
    rw [h, Real.log_div (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity),
      Real.log_exp]
    ring
  have h1 : Filter.Tendsto (fun x : ℝ => Real.exp (-(2 * x))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) Filter.tendsto_id)
  have h2 := (tendsto_const_nhds (x := Real.log 2)).sub ((h1.const_add 1).log (by norm_num))
  rw [show (fun x : ℝ => x - Real.log (Real.cosh x))
      = fun x => Real.log 2 - Real.log (1 + Real.exp (-(2 * x))) from funext e]
  simpa using h2
