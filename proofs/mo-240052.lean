import OMAStatements.S_mo_240052

open MeasureTheory Set InnerProductSpace in
theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  have hpos : ∀ n, 0 < ∫ t in (0:ℝ)..T, psi t * Real.exp (-lam n * (T - t)) := by
    intro n
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (hc.mul (by fun_prop)).intervalIntegrable _ _
    · intro t ht
      exact mul_pos (hp t (Ioo_subset_Icc_self ht)) (Real.exp_pos _)
    · exact hT
  have hzero : ∀ n, ⟪b n, f⟫_ℝ = 0 := by
    intro n
    have := hf n
    rw [inner_smul_right] at this
    rw [real_inner_comm]
    exact (mul_eq_zero.mp this).resolve_left (hpos n).ne'
  refine b.repr.injective (lp.ext (funext fun i => ?_))
  rw [HilbertBasis.repr_apply_apply, hzero i, map_zero]
  rfl
