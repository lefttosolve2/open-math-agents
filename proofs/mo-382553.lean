import OMAStatements.S_mo_382553

namespace OMA.P_mo_382553
open OMA.S_mo_382553

theorem solution : ∀ r : ℝ, 0 < r →
    (0 : ℂ) ∈ Metric.ball 0 r ∧
    ∃ z w : ℂ, z ≠ w ∧ z ∈ Metric.sphere 0 r ∧ w ∈ Metric.sphere 0 r ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) r, dist (0 : ℂ) z ≤ dist 0 u) ∧
      (∀ u ∈ Metric.sphere (0 : ℂ) r, dist (0 : ℂ) w ≤ dist 0 u) := by
  intro r hr
  refine ⟨Metric.mem_ball_self hr, (r : ℂ), -(r : ℂ), ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h2 : ((2 * r : ℝ) : ℂ) = 0 := by push_cast; linear_combination h
    have h2r : 2 * r = 0 := Complex.ofReal_eq_zero.mp h2
    linarith
  · simp [Complex.norm_real, abs_of_pos hr]
  · simp [Complex.norm_real, abs_of_pos hr]
  · intro u hu
    rw [Metric.mem_sphere, dist_comm] at hu
    rw [hu, dist_comm, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]
  · intro u hu
    rw [Metric.mem_sphere, dist_comm] at hu
    rw [hu, dist_comm, dist_zero_right, norm_neg, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hr)]

end OMA.P_mo_382553

theorem OMA.solution : type_of% @OMA.S_mo_382553.main := OMA.P_mo_382553.solution
