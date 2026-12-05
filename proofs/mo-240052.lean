import OMAStatements.S_mo_240052
open MeasureTheory Set InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_240052.main := by
  intro H _ _ _ b lam T hT psi hc hp f hf
  have hpos : ∀ n, 0 < ∫ t in 0..T, psi t * Real.exp (-lam n * (T-t)) := by
    intro n
    apply intervalIntegral.integral_pos hT
    · exact (hc.mul (by fun_prop)).continuousOn
    · intro t ht
      exact (mul_pos (hp t ⟨le_of_lt ht.1, ht.2⟩) (Real.exp_pos _)).le
    · exact ⟨0, ⟨le_rfl, hT.le⟩, mul_pos (hp 0 ⟨le_rfl, hT.le⟩) (Real.exp_pos _)⟩
  have hz : ∀ n, ⟪b n, f⟫_ℝ = 0 := by
    intro n
    have hh := hf n
    rw [inner_smul_right] at hh
    have hinner : ⟪f, b n⟫_ℝ = 0 := (mul_eq_zero.mp hh).resolve_left (ne_of_gt (hpos n))
    simpa [real_inner_comm] using hinner
  apply b.repr.injective
  ext n
  simp [HilbertBasis.repr_apply_apply, hz]