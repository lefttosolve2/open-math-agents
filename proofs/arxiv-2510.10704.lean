import OMAStatements.S_arxiv_2510_10704
import Mathlib

/-!
Change of variables z = ℓ • w turns the mollified value into the integral of
u (x₀ - ℓ • w) * ρ w, which lives on the unit ball since ρ vanishes outside it.
Both integrands are integrable (ρ is bounded), so the difference is a single
integral over the ball, bounded by the integral of its absolute value.
-/

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_arxiv_2510_10704.main := by
  intro d u v ρ x₀ hu hv _ hρ hsupp _ _ ℓ hℓ
  have hpow : (0:ℝ) < ℓ ^ d := pow_pos hℓ d
  have key : (ℓ ^ d)⁻¹ * OMA.S_arxiv_2510_10704.mollified u ρ ℓ x₀
      = (ℓ ^ d)⁻¹ * ∫ w, u (x₀ - ℓ • w) * ρ w := by
    rw [← integral_const_mul]
    have h1 := Measure.integral_comp_smul (volume : Measure (OMA.S_arxiv_2510_10704.Space d))
      (fun z => (ℓ ^ d)⁻¹ * (u (x₀ - z) * ρ (ℓ⁻¹ • z))) ℓ
    simp only [finrank_euclideanSpace_fin, inv_smul_smul₀ hℓ.ne', smul_eq_mul] at h1
    rw [abs_of_pos (inv_pos.mpr hpow)] at h1
    rw [OMA.S_arxiv_2510_10704.mollified]
    exact h1.symm
  have hM := mul_left_cancel₀ (inv_ne_zero hpow.ne') key
  have hρ0 : ∀ w, w ∉ ball (0 : OMA.S_arxiv_2510_10704.Space d) 1 → ρ w = 0 :=
    fun w hw => image_eq_zero_of_notMem_tsupport (fun h => hw (hsupp h))
  have hI : ∫ w, u (x₀ - ℓ • w) * ρ w = ∫ w in ball 0 1, u (x₀ - ℓ • w) * ρ w :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun w hw => by rw [hρ0 w hw, mul_zero])).symm
  have hcont : Continuous ρ := hρ.continuous
  have hcs : HasCompactSupport ρ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport ρ) (isBounded_ball.subset hsupp)
  obtain ⟨K, hK⟩ := hcont.bounded_above_of_compact_support hcs
  have hu1 : Integrable (fun w => u (x₀ - ℓ • w)) :=
    (hu.comp_sub_left x₀).comp_smul hℓ.ne'
  have hint1 : Integrable (fun w => u (x₀ - ℓ • w) * ρ w) :=
    hu1.mul_bdd hcont.aestronglyMeasurable (ae_of_all _ hK)
  have hint2 : IntegrableOn (fun w => ρ w * v w) (ball 0 1) :=
    hv.bdd_mul hcont.aestronglyMeasurable (ae_of_all _ hK)
  have hdiff : OMA.S_arxiv_2510_10704.mollified u ρ ℓ x₀ - ∫ w in ball 0 1, ρ w * v w
      = ∫ w in ball 0 1, (u (x₀ - ℓ • w) - v w) * ρ w := by
    rw [hM, hI, ← integral_sub hint1.integrableOn hint2]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    ring
  rw [hdiff]
  have h2 := norm_integral_le_integral_norm (μ := volume.restrict (ball (0 : OMA.S_arxiv_2510_10704.Space d) 1))
    (fun w => (u (x₀ - ℓ • w) - v w) * ρ w)
  simp only [Real.norm_eq_abs, abs_mul] at h2
  exact h2
