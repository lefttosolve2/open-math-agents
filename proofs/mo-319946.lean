import OMAStatements.S_mo_319946

namespace OMA.X_mo_319946
open OMA.S_mo_319946

abbrev E := EuclideanSpace ℝ (Fin 1)

theorem quad_id (x x' : E) (α : ℝ) :
    ‖α • x + (1 - α) • x'‖ ^ 2
      = α * ‖x‖ ^ 2 + (1 - α) * ‖x'‖ ^ 2 - α * (1 - α) * ‖x - x'‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  ring

theorem uc (ε : ℝ) (hε : 0 ≤ ε) :
    IsUniformlyConvex (d := 1) 2 1 (fun x => ‖x‖ ^ 2 / 2 + ε * ‖x‖) := by
  intro x x' α hα
  obtain ⟨h0, h1⟩ := hα
  have hq := quad_id x x' α
  have htri : ‖α • x + (1 - α) • x'‖ ≤ α * ‖x‖ + (1 - α) * ‖x'‖ := by
    calc ‖α • x + (1 - α) • x'‖ ≤ ‖α • x‖ + ‖(1 - α) • x'‖ := norm_add_le _ _
      _ = α * ‖x‖ + (1 - α) * ‖x'‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith)]
  rw [Real.rpow_two]
  have := mul_le_mul_of_nonneg_left htri hε
  linarith

theorem conj0 : fenchelConjugate (d := 1) (fun x => ‖x‖ ^ 2 / 2 + 0 * ‖x‖)
    = fun y => ‖y‖ ^ 2 / 2 := by
  funext y
  apply IsGreatest.csSup_eq
  refine ⟨⟨y, ?_⟩, ?_⟩
  · simp only; rw [real_inner_self_eq_norm_sq]; ring
  · rintro _ ⟨x, rfl⟩
    simp only
    have := norm_sub_sq_real x y
    nlinarith [sq_nonneg ‖x - y‖]

theorem conjε (ε : ℝ) (y : E) (hy : ‖y‖ ≤ ε) :
    fenchelConjugate (d := 1) (fun x => ‖x‖ ^ 2 / 2 + ε * ‖x‖) y = 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, by simp⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  simp only
  have h1 := real_inner_le_norm x y
  have h2 : ‖x‖ * ‖y‖ ≤ ‖x‖ * ε := mul_le_mul_of_nonneg_left hy (norm_nonneg x)
  nlinarith [sq_nonneg ‖x‖, norm_nonneg x]

end OMA.X_mo_319946

open OMA.S_mo_319946 OMA.X_mo_319946 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319946.main) := by
  intro h
  obtain ⟨c, hc, hmain⟩ := h 1 2 1 le_rfl one_pos
  set ε : ℝ := 1 / (2 * c) with hεdef
  have hε : 0 < ε := by positivity
  set e : E := EuclideanSpace.single 0 1 with he_def
  have he : ‖e‖ = 1 := by simp [e]
  set y : E := (ε / 2) • e with hy_def
  have hy : ‖y‖ = ε / 2 := by
    rw [hy_def, norm_smul, he, mul_one, Real.norm_of_nonneg (by positivity)]
  have H := hmain (fun x => ‖x‖ ^ 2 / 2 + 0 * ‖x‖) (fun x => ‖x‖ ^ 2 / 2 + ε * ‖x‖) ε
    (uc 0 le_rfl) (uc ε hε.le) hε (fun x => by
      rw [show ‖x‖ ^ 2 / 2 + 0 * ‖x‖ - (‖x‖ ^ 2 / 2 + ε * ‖x‖) = -(ε * ‖x‖) by ring, abs_neg,
        abs_of_nonneg (by positivity)]) y
  have g1 : gradient (fenchelConjugate (d := 1) (fun x => ‖x‖ ^ 2 / 2 + 0 * ‖x‖)) y = y := by
    rw [conj0]
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    have := HasFDerivAt.mul_const (hasStrictFDerivAt_norm_sq y).hasFDerivAt (1 / 2 : ℝ)
    have hf : (fun y : E => ‖y‖ ^ 2 / 2) = fun y => ‖y‖ ^ 2 * (1 / 2) := by funext z; ring
    rw [hf]
    refine this.congr_fderiv ?_
    ext z
    simp [InnerProductSpace.toDual_apply_apply]
    try ring
  have g2 : gradient (fenchelConjugate (d := 1) (fun x => ‖x‖ ^ 2 / 2 + ε * ‖x‖)) y = 0 := by
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    apply (hasFDerivAt_const (0:ℝ) y).congr_of_eventuallyEq
    have : ∀ᶠ z in nhds y, ‖z‖ < ε := by
      apply (isOpen_lt continuous_norm continuous_const).mem_nhds
      show ‖y‖ < ε
      rw [hy]; linarith
    filter_upwards [this] with z hz
    exact conjε ε z hz.le
  rw [g1, g2, sub_zero, hy] at H
  have hce : c * ε = 1 / 2 := by rw [hεdef]; field_simp
  have : c * ε * (ε / 2) = ε / 4 := by rw [hce]; ring
  linarith
