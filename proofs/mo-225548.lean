import OMAStatements.S_mo_225548

open Complex

-- A real line through the origin meets the unit circle only at real points.
-- Upstream: formal-conjectures statements/mo-225548.lean:0 (declaration OMA.S_mo_225548.main)
-- Credit: @gpu7 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_225548.main := by
  intro k z h
  have hk : (1 : ℝ) + k ^ 2 ≠ 0 := by nlinarith [sq_nonneg k]
  have hsq : z ^ 2 * ((1 + k ^ 2 : ℝ) : ℂ) = 1 := by
    have hcalc : z ^ 2 * (1 + (k : ℂ) ^ 2) - 1 = 0 := by
      convert h using 1
      ring
    have hcast : (1 : ℂ) + (k : ℂ) ^ 2 = ((1 + k ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast] at hcalc
    linear_combination hcalc
  set r : ℝ := Real.sqrt (1 / (1 + k ^ 2))
  have hr : r ^ 2 = 1 / (1 + k ^ 2) := by
    rw [Real.sq_sqrt]
    positivity
  have hz : z ^ 2 = ((r : ℝ) : ℂ) ^ 2 := by
    apply mul_right_cancel₀ (b := ((1 + k ^ 2 : ℝ) : ℂ))
    · exact_mod_cast hk
    · calc
        z ^ 2 * ((1 + k ^ 2 : ℝ) : ℂ) = 1 := hsq
        _ = (((r ^ 2 * (1 + k ^ 2) : ℝ) : ℂ)) := by
          rw [hr]
          field_simp [hk]
          simp
        _ = ((r : ℂ) ^ 2) * ((1 + k ^ 2 : ℝ) : ℂ) := by
          push_cast
          ring
  rcases (sq_eq_sq_iff_eq_or_eq_neg).1 hz with hzr | hzr
  · rw [hzr]; simp
  · rw [hzr]; simp
