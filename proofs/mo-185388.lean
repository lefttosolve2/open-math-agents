import OMAStatements.S_mo_185388

-- Problem: a curvature equation for a limaçon (MathOverflow 185388)
-- Upstream: statements/mo-185388.lean (declaration OMA.S_mo_185388.main)
-- x'^2 + y'^2 = 5 + 4 cos t and x'y'' - x''y' = 9 + 6 cos t, both positive;
-- the equation becomes 2 (5 + 4 cos t) = 9 + 6 cos t.

namespace OMA.P185388

open OMA.S_mo_185388

theorem derivs (t : ℝ) : HasDerivAt x (x1 t) t ∧ HasDerivAt y (y1 t) t ∧ HasDerivAt x1 (x2 t) t ∧
    HasDerivAt y1 (y2 t) t := by
  have h2 : HasDerivAt (fun t : ℝ => 2 * t) 2 t := by
    simpa using (hasDerivAt_id t).const_mul 2
  have c2 := (Real.hasDerivAt_cos (2 * t)).comp t h2
  have s2 := (Real.hasDerivAt_sin (2 * t)).comp t h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := ((Real.hasDerivAt_cos t).add c2).add_const 1
    exact h.congr_deriv (by simp only [x1]; ring)
  · have h := (Real.hasDerivAt_sin t).add s2
    exact h.congr_deriv (by simp only [y1]; ring)
  · have h := (Real.hasDerivAt_sin t).neg.sub (s2.const_mul 2)
    exact h.congr_deriv (by simp only [x2]; ring)
  · have h := (Real.hasDerivAt_cos t).add (c2.const_mul 2)
    exact h.congr_deriv (by simp only [y2]; ring)

theorem speed (t : ℝ) : x1 t ^ 2 + y1 t ^ 2 = 5 + 4 * Real.cos t := by
  simp only [x1, y1, Real.sin_two_mul, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq t
  linear_combination (1 + 8 * Real.cos t + 16 * Real.cos t ^ 2) * this

theorem curv (t : ℝ) : x1 t * y2 t - x2 t * y1 t = 9 + 6 * Real.cos t := by
  simp only [x1, y1, x2, y2, Real.sin_two_mul, Real.cos_two_mul]
  have := Real.sin_sq_add_cos_sq t
  linear_combination (1 + 12 * Real.cos t + 32 * Real.cos t ^ 2) * this

end OMA.P185388

open OMA.P185388 OMA.S_mo_185388 in
theorem OMA.solution : type_of% @OMA.S_mo_185388.main := by
  refine ⟨derivs, fun t => ?_⟩
  rw [speed, curv]
  have hc1 := Real.neg_one_le_cos t
  have hA : 0 < 5 + 4 * Real.cos t := by linarith
  have hK : 0 < 9 + 6 * Real.cos t := by linarith
  rw [abs_of_pos hK]
  have hr : (5 + 4 * Real.cos t) ^ (3 / 2 : ℝ) =
      (5 + 4 * Real.cos t) * Real.sqrt (5 + 4 * Real.cos t) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hA, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hr]
  have hs : 0 < Real.sqrt (5 + 4 * Real.cos t) := Real.sqrt_pos.2 hA
  rw [div_eq_iff hK.ne']
  constructor
  · intro h
    have : 2 * (5 + 4 * Real.cos t) = 9 + 6 * Real.cos t := by
      have h' : (2 * (5 + 4 * Real.cos t) - (9 + 6 * Real.cos t)) *
          Real.sqrt (5 + 4 * Real.cos t) = 0 := by linear_combination h
      rcases mul_eq_zero.1 h' with h0 | h0
      · linarith
      · exact absurd h0 hs.ne'
    linarith
  · intro h
    rw [h]; ring
