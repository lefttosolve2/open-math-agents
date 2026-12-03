import OMAStatements.S_mo_240052

-- Problem: How can a sequence of functions be dense in L^2
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_240052.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  have hpos : ∀ n, 0 < ∫ t in (0:ℝ)..T, psi t * Real.exp (-lam n * (T - t)) := by
    intro n
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact Continuous.intervalIntegrable
        (hc.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))) _ _
    · intro t ht
      exact mul_pos (hp t (Set.Ioo_subset_Icc_self ht)) (Real.exp_pos _)
    · exact hT
  have h0 : ∀ n, inner ℝ (b n) f = 0 := by
    intro n
    have h := hf n
    rw [inner_smul_right] at h
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h (hpos n).ne'
    · rw [real_inner_comm]; exact h
  have hr : b.repr f = 0 := by
    ext n
    rw [HilbertBasis.repr_apply_apply, h0 n]
    rfl
  exact (LinearIsometryEquiv.map_eq_zero_iff b.repr).mp hr
