import OMAStatements.S_mse_1252685
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1252685.main := by
  intro x y z a b c k hx hy hz h1 h2 h3
  have hp : 0 < x ^ (b + c - a) * y ^ (c + a - b) * z ^ (a + b - c) := by positivity
  rw [← Real.exp_log hp, Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hx, Real.log_rpow hy, Real.log_rpow hz, h1, h2, h3]
  convert Real.exp_zero using 2
  ring
