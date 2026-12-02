import OMAStatements.S_mo_350878

-- Credit: @Oceanswave

/-!
# Counterexample to strict contractivity from nonnegative Hermitian eigenvalues (MO 350878)

On the one-dimensional complex Hilbert space `ℂ`, the nonzero skew-Hermitian operator
`G = i · 1` satisfies `G + G† = 0`, so every eigenvalue of `G + G†` has real part `0 ≥ 0`.
Yet `exp(-t G) * exp(-t G†) = exp(-t (G + G†)) = exp(0) = 1` has operator norm `1`,
refuting the claimed strict contractivity `< 1` for `t > 0`.
-/

namespace OMA.P_mo_350878

noncomputable def G : ℂ →L[ℂ] ℂ := Complex.I • (1 : ℂ →L[ℂ] ℂ)

lemma G_adjoint : G.adjoint = (-Complex.I) • (1 : ℂ →L[ℂ] ℂ) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x y
  simp only [G, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.one_def,
    ContinuousLinearMap.id_apply, inner_smul_left, inner_smul_right, map_neg, Complex.conj_I,
    neg_neg]

lemma G_add_adjoint : G + G.adjoint = 0 := by
  rw [G_adjoint]
  ext
  simp [G]

end OMA.P_mo_350878

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_350878.main) := by
  intro h
  have hiff := h ℂ OMA.P_mo_350878.G
  have hrhs : ∀ (z : ℂ) (v : ℂ), v ≠ 0 →
      (OMA.P_mo_350878.G + OMA.P_mo_350878.G.adjoint) v = z • v → 0 ≤ z.re := by
    intro z v hv hev
    rw [OMA.P_mo_350878.G_add_adjoint, zero_apply, smul_eq_mul] at hev
    have hz : z = 0 := (mul_eq_zero.mp hev.symm).resolve_right hv
    rw [hz, Complex.zero_re]
  have hlt := (hiff.mpr hrhs) 1 one_pos
  rw [Complex.ofReal_one] at hlt
  have hcomm : Commute ((-(1 : ℂ)) • OMA.P_mo_350878.G)
      ((-(1 : ℂ)) • OMA.P_mo_350878.G.adjoint) := by
    show _ * _ = _ * _
    rw [OMA.P_mo_350878.G_adjoint]
    ext
    simp [OMA.P_mo_350878.G]
  have hsum : (-(1 : ℂ)) • OMA.P_mo_350878.G +
      (-(1 : ℂ)) • OMA.P_mo_350878.G.adjoint = 0 := by
    rw [OMA.P_mo_350878.G_adjoint]
    ext
    simp [OMA.P_mo_350878.G]
  have hexp : NormedSpace.exp ((-(1 : ℂ)) • OMA.P_mo_350878.G) *
      NormedSpace.exp ((-(1 : ℂ)) • OMA.P_mo_350878.G.adjoint) = 1 := by
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℂ) hcomm
      ((NormedSpace.expSeries_radius_eq_top ℂ (ℂ →L[ℂ] ℂ)).symm ▸ edist_lt_top _ _)
      ((NormedSpace.expSeries_radius_eq_top ℂ (ℂ →L[ℂ] ℂ)).symm ▸ edist_lt_top _ _),
      hsum, NormedSpace.exp_zero]
  rw [hexp] at hlt
  have hle : (1 : ℝ) ≤ ‖(1 : ℂ →L[ℂ] ℂ)‖ := by
    have h1 : ‖(1 : ℂ)‖ ≤ ‖(1 : ℂ →L[ℂ] ℂ)‖ * ‖(1 : ℂ)‖ :=
      ContinuousLinearMap.le_opNorm (1 : ℂ →L[ℂ] ℂ) (1 : ℂ)
    simpa only [norm_one, mul_one] using h1
  exact not_lt_of_ge hle hlt
