import OMAStatements.S_mo_359321
import Mathlib

/-!
Frame e₁ = (cos x, sin x), e₂ = (-sin x, cos x) and φ (x, y) = (x + cos x, y + sin x).
Its derivative is computed from the chain rule; at (π/2, 0) it kills (1, 0), so no
differentiable left inverse can exist (the chain rule would give the identity there).
-/

theorem OMA.solution : type_of% @OMA.S_mo_359321.main := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ × ℝ), ∀ p : ℝ × ℝ,
      HasFDerivAt (fun q : ℝ × ℝ => (q.1 + Real.cos q.1, q.2 + Real.sin q.1)) (D p) p ∧
      ∀ u : ℝ × ℝ, D p u = ((1 - Real.sin p.1) * u.1, u.2 + Real.cos p.1 * u.1) := by
    refine ⟨fun p => (ContinuousLinearMap.fst ℝ ℝ ℝ + (-Real.sin p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ + Real.cos p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ),
      fun p => ⟨?_, fun u => ?_⟩⟩
    · exact (hasFDerivAt_fst.add ((Real.hasDerivAt_cos p.1).comp_hasFDerivAt p hasFDerivAt_fst)).prodMk
        (hasFDerivAt_snd.add ((Real.hasDerivAt_sin p.1).comp_hasFDerivAt p hasFDerivAt_fst))
    · show (u.1 + -Real.sin p.1 * u.1, u.2 + Real.cos p.1 * u.1) = _
      rw [Prod.mk.injEq]
      exact ⟨by ring, rfl⟩
  refine ⟨fun p => (Real.cos p.1, Real.sin p.1), fun p => (-Real.sin p.1, Real.cos p.1),
    fun q => (q.1 + Real.cos q.1, q.2 + Real.sin q.1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (Real.contDiff_cos.comp contDiff_fst).prodMk (Real.contDiff_sin.comp contDiff_fst)
  · exact (Real.contDiff_sin.comp contDiff_fst).neg.prodMk (Real.contDiff_cos.comp contDiff_fst)
  · intro p
    refine ⟨Real.cos_sq_add_sin_sq _, ?_, ?_⟩
    · show (-Real.sin p.1) ^ 2 + Real.cos p.1 ^ 2 = 1
      rw [neg_sq]
      exact Real.sin_sq_add_cos_sq _
    · show Real.cos p.1 * -Real.sin p.1 + Real.sin p.1 * Real.cos p.1 = 0
      ring
  · intro p
    rw [smul_smul, one_div_mul_cancel (Real.sqrt_ne_zero'.mpr two_pos), one_smul]
    rfl
  · intro p u
    rw [(hD p).1.fderiv]
    exact (hD p).2 u
  · intro p
    rw [Matrix.det_fin_two_of]
    ring
  · rintro ⟨ψ, hψ, hl⟩
    have h1 := (hψ _).hasFDerivAt.comp ((Real.pi / 2, 0) : ℝ × ℝ) (hD (Real.pi / 2, 0)).1
    have h2 : HasFDerivAt (ψ ∘ fun q : ℝ × ℝ => (q.1 + Real.cos q.1, q.2 + Real.sin q.1))
        (ContinuousLinearMap.id ℝ (ℝ × ℝ)) ((Real.pi / 2, 0) : ℝ × ℝ) := by
      rw [show (ψ ∘ fun q : ℝ × ℝ => (q.1 + Real.cos q.1, q.2 + Real.sin q.1)) = id from funext hl]
      exact hasFDerivAt_id _
    have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L ((1 : ℝ), (0 : ℝ))) (h1.unique h2)
    have h0 : D (Real.pi / 2, 0) ((1 : ℝ), (0 : ℝ)) = 0 := by
      rw [(hD _).2, Real.sin_pi_div_two, Real.cos_pi_div_two]
      norm_num
    simp only [ContinuousLinearMap.comp_apply, h0, map_zero, ContinuousLinearMap.id_apply] at h4
    exact absurd (congrArg Prod.fst h4) (by norm_num)
