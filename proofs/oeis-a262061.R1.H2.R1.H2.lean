import OMAReductions.R_oeis_a262061_R1_H2_R1
import Mathlib

-- Step oeis-a262061.R1.H2.R1.H2: hypothesis H2 of reduction oeis-a262061.R1.H2.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


theorem OMA.solution : OMA.R_oeis_a262061_R1_H2_R1.H2 := by
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n from hn)
  have h : 1 + 1 / (n : ℝ) < Real.exp (1 / (n : ℝ)) := by
    rw [add_comm]
    exact Real.add_one_lt_exp (by positivity)
  calc
    _ < Real.exp (1 / (n : ℝ)) ^ n := pow_lt_pow_left₀ h (by positivity) (by omega)
    _ = Real.exp 1 := by rw [← Real.exp_nat_mul, mul_one_div_cancel hn0.ne']
