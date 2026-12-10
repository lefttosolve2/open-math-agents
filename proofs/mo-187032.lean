import OMAStatements.S_mo_187032
import Mathlib

open OMA.S_mo_187032 MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_187032.main) := by
  intro hmain
  classical
  let ξ : SignedMeasure unitInterval → ℝ := fun μ => if μ = 0 then 0 else 1
  have hcond : TimeChangeCondition (∅ : Set C(unitInterval, unitInterval)) ξ := by
    intro ε hε
    exact ⟨1, one_pos, fun _ hu => hu.elim⟩
  have hcont : @Continuous _ _ weakStar inferInstance ξ :=
    hmain ∅ (fun _ hu => hu.elim) ξ hcond
  let μ₀ : SignedMeasure unitInterval := (Measure.dirac (0 : unitInterval)).toSignedMeasure
  have hμ₀_ne : μ₀ ≠ 0 := by
    intro h0
    have hev := congrArg (fun ν : SignedMeasure unitInterval => ν Set.univ) h0
    simp [μ₀] at hev
  let g : ℝ → SignedMeasure unitInterval := fun c => c • μ₀
  have hg_cont : @Continuous _ _ inferInstance weakStar g := by
    rw [continuous_induced_rng]
    rw [continuous_pi_iff]
    intro f
    have heq : (fun c : ℝ => ∫ᵛ t, f t ∂<•(c • μ₀)) =
        fun c : ℝ => c * ∫ᵛ t, f t ∂<•μ₀ := by
      ext c
      exact VectorMeasure.integral_smul_vectorMeasure (f := fun t => f t) c
    change Continuous (fun c : ℝ => ∫ᵛ t, f t ∂<•(c • μ₀))
    rw [heq]
    exact continuous_id.mul continuous_const
  have hcomp : Continuous (ξ ∘ g) :=
    @Continuous.comp _ _ _ inferInstance weakStar inferInstance _ _ hcont hg_cont
  have hlim : Filter.Tendsto (ξ ∘ g) (nhds 0) (nhds ((ξ ∘ g) 0)) := hcomp.continuousAt
  have h0 : (ξ ∘ g) 0 = 0 := by simp [ξ, g]
  rw [h0] at hlim
  have hball : Set.Iio (1 / 2 : ℝ) ∈ nhds (0 : ℝ) := Iio_mem_nhds (by norm_num)
  have hpre : (ξ ∘ g) ⁻¹' Set.Iio (1 / 2 : ℝ) ∈ nhds (0 : ℝ) := hlim hball
  rw [Metric.mem_nhds_iff] at hpre
  obtain ⟨δ, hδ, hsub⟩ := hpre
  have hmem : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
    linarith
  have hlt : ξ (g (δ / 2)) < 1 / 2 := hsub hmem
  have hne : g (δ / 2) ≠ 0 := by
    intro hzero
    have hinv := congrArg (fun ν : SignedMeasure unitInterval => (δ / 2)⁻¹ • ν) hzero
    simp only [g, smul_smul, inv_mul_cancel₀ (half_pos hδ).ne', one_smul, smul_zero] at hinv
    exact hμ₀_ne hinv
  have h1 : ξ (g (δ / 2)) = 1 := if_neg hne
  linarith
