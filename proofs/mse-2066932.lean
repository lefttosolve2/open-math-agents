import OMAStatements.S_mse_2066932

-- Problem: mse-2066932: algebraic values from a tetrahedron question. With s = √2, u = 2241 - 1584 s and v = (6 + 3 s)/8
-- Verified locally (Lean 4.19.0 + Mathlib v4.19.0) in ExperimentEML
-- experiments/lefttosolve/LTSBatch2.lean; the LTS checker is the arbiter.

theorem OMA.solution : type_of% @OMA.S_mse_2066932.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s u v
    have hs : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have h4 : (1 + s) ^ 4 = 17 + 12 * s := by linear_combination (s ^ 2 + 4 * s + 8) * hs
    have hpos : (0 : ℝ) < 17 + 12 * s := by linarith
    have hu : u = 2241 - 1584 * s := by
      show 9*(1-2*s)^2/(1+s)^4 = 2241 - 1584 * s
      rw [h4, div_eq_iff hpos.ne']
      linear_combination (19044 : ℝ) * hs
    have hv : v = (6 + 3 * s) / 8 := by
      show 3/(4*s)*(1+s) = (6 + 3 * s) / 8
      rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) (by norm_num)]
      linear_combination (-12 : ℝ) * hs
    rw [hu, hv]
    constructor
    · linear_combination (1584 ^ 2 : ℝ) * hs
    · linear_combination (9 / 2 : ℝ) * hs
  · have := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    linear_combination (9 : ℝ) * this
  · have := Real.sq_sqrt (show (0:ℝ) ≤ 7 by norm_num)
    linear_combination (4 : ℝ) * this
  · have h1 := Real.sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)
    have h2 := Real.sq_sqrt (Real.sqrt_nonneg 11)
    have h4 : Real.sqrt (Real.sqrt 11) ^ 4 = 11 := by
      rw [show Real.sqrt (Real.sqrt 11) ^ 4 = (Real.sqrt (Real.sqrt 11) ^ 2) ^ 2 by ring, h2, h1]
    linear_combination (81 : ℝ) * h4
