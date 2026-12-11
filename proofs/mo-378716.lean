import OMAStatements.S_mo_378716

open OMA.S_mo_378716
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_378716.main := by
  intro E _ _ L Λ d dStar D DStar η hL hd hD hdL hcomm hdη hdStarη hcurv
  have hdΛη : d (Λ η) = Complex.I • DStar η := by
    have h := hcomm η
    rw [hdη, map_zero, zero_sub] at h
    simpa [neg_smul] using congr_arg Neg.neg h
  have hinner : ⟪Λ η, Λ η⟫_ℂ = -(1 / (2 * (Real.pi : ℂ))) * ⟪DStar η, DStar η⟫_ℂ := by
    calc
      ⟪Λ η, Λ η⟫_ℂ = ⟪η, L (Λ η)⟫_ℂ := (hL η (Λ η)).symm
      _ = ⟪η, (Complex.I / (2 * (Real.pi : ℂ))) • (D (d (Λ η)) + d (D (Λ η)))⟫_ℂ := by rw [hcurv]
      _ = (Complex.I / (2 * (Real.pi : ℂ))) * (⟪η, D (d (Λ η))⟫_ℂ + ⟪η, d (D (Λ η))⟫_ℂ) := by
        rw [inner_smul_right, inner_add_right]
      _ = (Complex.I / (2 * (Real.pi : ℂ))) * (⟪DStar η, d (Λ η)⟫_ℂ + ⟪dStar η, D (Λ η)⟫_ℂ) := by
        rw [hD η (d (Λ η)), hd η (D (Λ η))]
      _ = (Complex.I / (2 * (Real.pi : ℂ))) * ⟪DStar η, Complex.I • DStar η⟫_ℂ := by
        rw [hdStarη, inner_zero_left, add_zero, hdΛη]
      _ = (Complex.I / (2 * (Real.pi : ℂ))) * (Complex.I * ⟪DStar η, DStar η⟫_ℂ) := by
        rw [inner_smul_right]
      _ = -(1 / (2 * (Real.pi : ℂ))) * ⟪DStar η, DStar η⟫_ℂ := by
        ring_nf; rw [Complex.I_sq]; ring
  have hre : (⟪Λ η, Λ η⟫_ℂ).re = -(1 / (2 * Real.pi)) * (⟪DStar η, DStar η⟫_ℂ).re := by
    have := congr_arg Complex.re hinner
    have h2 : (-(1 / (2 * (Real.pi : ℂ))) : ℂ) = (-(1 / (2 * Real.pi)) : ℝ) := by push_cast; rfl
    rw [h2, Complex.re_ofReal_mul] at this
    exact this
  have hΛ_eq : (⟪Λ η, Λ η⟫_ℂ).re = ‖Λ η‖ ^ 2 := by
    simpa [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ) (Λ η))
  have hD_eq : (⟪DStar η, DStar η⟫_ℂ).re = ‖DStar η‖ ^ 2 := by
    simpa [RCLike.re_eq_complex_re] using (inner_self_eq_norm_sq (𝕜 := ℂ) (DStar η))
  have hΛ_nonneg : 0 ≤ (⟪Λ η, Λ η⟫_ℂ).re := by rw [hΛ_eq]; positivity
  have hD_nonneg : 0 ≤ (⟪DStar η, DStar η⟫_ℂ).re := by rw [hD_eq]; positivity
  have hpi : 0 < 1 / (2 * Real.pi) := by positivity
  have hΛ_re0 : (⟪Λ η, Λ η⟫_ℂ).re = 0 := by nlinarith
  have hD_re0 : (⟪DStar η, DStar η⟫_ℂ).re = 0 := by nlinarith
  have hΛ0 : Λ η = 0 := by
    rw [hΛ_eq] at hΛ_re0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hΛ_re0)
  have hD0 : DStar η = 0 := by
    rw [hD_eq] at hD_re0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hD_re0)
  have hdStarL : dStar (L η) = Complex.I • D η := by
    apply ext_inner_left ℂ
    intro x
    have h1 : ⟪x, dStar (L η)⟫_ℂ = ⟪d x, L η⟫_ℂ := by
      have := congr_arg (starRingEnd ℂ) (hd (L η) x)
      simpa [inner_conj_symm] using this.symm
    have h2 : ⟪Λ x, dStar η⟫_ℂ = ⟪d (Λ x), η⟫_ℂ := by
      have := congr_arg (starRingEnd ℂ) (hd η (Λ x))
      simpa [inner_conj_symm] using this.symm
    calc
      ⟪x, dStar (L η)⟫_ℂ = ⟪d x, L η⟫_ℂ := h1
      _ = ⟪Λ (d x), η⟫_ℂ := hL (d x) η
      _ = ⟪Λ (d x) - d (Λ x), η⟫_ℂ + ⟪d (Λ x), η⟫_ℂ := by rw [inner_sub_left]; ring
      _ = ⟪-Complex.I • DStar x, η⟫_ℂ + ⟪Λ x, dStar η⟫_ℂ := by rw [hcomm x, h2]
      _ = ⟪-Complex.I • DStar x, η⟫_ℂ := by rw [hdStarη, inner_zero_right, add_zero]
      _ = starRingEnd ℂ (-Complex.I) * ⟪DStar x, η⟫_ℂ := by rw [inner_smul_left]
      _ = Complex.I * ⟪x, D η⟫_ℂ := by rw [map_neg, Complex.conj_I, neg_neg, hD x η]
      _ = ⟪x, Complex.I • D η⟫_ℂ := (inner_smul_right x (D η) Complex.I).symm
  refine ⟨hΛ0, hD0, ?_⟩
  rw [hdStarL, hdL, hdη, map_zero, map_zero, add_zero, map_smul, map_zero, zero_add]
