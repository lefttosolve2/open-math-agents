import OMAStatements.S_mo_240052

-- Problem: mo-240052
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  have hzero : ∀ n, inner ℝ (b n) f = 0 := by
    intro n
    have hpos : 0 < ∫ t in (0:ℝ)..T, psi t * Real.exp (-lam n * (T - t)) := by
      apply intervalIntegral.intervalIntegral_pos_of_pos_on
      · apply Continuous.intervalIntegrable
        exact hc.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))
      · intro t ht
        exact mul_pos (hp t ⟨ht.1.le, ht.2.le⟩) (Real.exp_pos _)
      · exact hT
    have h1 := hf n
    rw [real_inner_smul_right] at h1
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 hpos.ne'
    · rw [real_inner_comm]
      exact h2
  have h3 : b.repr f = 0 := by
    ext n
    rw [HilbertBasis.repr_apply_apply]
    simpa using hzero n
  exact (LinearIsometryEquiv.map_eq_zero_iff b.repr).1 h3
