import OMAStatements.S_arxiv_2503_19734
import Mathlib

open MeasureTheory Metric Set
open scoped ENNReal Pointwise

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_19734.main := by
  intro k hk f hf
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin k)) = k := by simp
  constructor
  · intro A hA
    unfold OMA.S_arxiv_2503_19734.surface
    rw [Measure.toSphere_apply' _ hA, hdim]
  · unfold OMA.S_arxiv_2503_19734.surface
    have hmp := (volume : Measure (EuclideanSpace ℝ (Fin k))).measurePreserving_homeomorphUnitSphereProd
    rw [hdim] at hmp
    have h1 : ∫⁻ x, f x = ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin k))), f x
        ∂(Measure.comap Subtype.val volume) := by
      rw [lintegral_subtype_comap (measurableSet_singleton _).compl f,
        restrict_compl_singleton]
    have h2 : ∫⁻ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin k))), f x
        ∂(Measure.comap Subtype.val volume)
        = ∫⁻ p, f ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin k)))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin k))).toSphere.prod
            (Measure.volumeIoiPow (k - 1))) := by
      rw [← hmp.lintegral_comp_emb (Homeomorph.measurableEmbedding _)]
      refine lintegral_congr fun x => ?_
      have h3 := homeomorphUnitSphereProd_symm_apply_coe (EuclideanSpace ℝ (Fin k))
        (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin k)) x)
      rw [Homeomorph.symm_apply_apply] at h3
      rw [← h3]
    have hmeas : Measurable (fun p : (sphere (0 : EuclideanSpace ℝ (Fin k)) 1) × (Ioi (0 : ℝ)) =>
        f ((p.2 : ℝ) • (p.1 : EuclideanSpace ℝ (Fin k)))) :=
      hf.comp ((measurable_subtype_coe.comp measurable_snd).smul
        (measurable_subtype_coe.comp measurable_fst))
    rw [h1, h2, lintegral_prod_symm' _ hmeas]
    unfold Measure.volumeIoiPow
    rw [lintegral_withDensity_eq_lintegral_mul _
      ((measurable_subtype_coe.pow_const _).ennreal_ofReal) hmeas.lintegral_prod_left']
    rw [← lintegral_subtype_comap measurableSet_Ioi]
    rfl
