import OMAStatements.S_mo_486561
import Mathlib

-- Problem: mo-486561
-- Upstream: https://mathoverflow.net/questions/486561
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory ProbabilityTheory


namespace OMA.Aux_mo_486561

lemma strong {W S : Type} [MeasurableSpace W] [MeasurableSpace S]
    [StandardBorelSpace S] [Nonempty S] (μ : Measure (W × S)) [IsProbabilityMeasure μ]
    (h : ∀ᵐ p ∂(μ.fst ⊗ₘ Kernel.prod μ.condKernel μ.condKernel), p.2.1 = p.2.2) :
    ∃ F : W → S, Measurable F ∧ (∀ᵐ p ∂μ, p.2 = F p.1) ∧
      μ = μ.fst.map (fun w => (w, F w)) := by
  let e := measurableEmbedding_embeddingReal S
  let F := fun w => e.invFun (∫ y, embeddingReal S y ∂μ.condKernel w)
  have hf : Measurable F := e.measurable_invFun.comp
    (e.measurable.stronglyMeasurable.integral_kernel (κ := μ.condKernel)).measurable
  have ha : ∀ᵐ p ∂μ, p.2 = F p.1 := by
    have hh : ∀ᵐ p ∂(μ.fst ⊗ₘ μ.condKernel), p.2 = F p.1 := by
      apply Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun measurable_snd
        (hf.comp measurable_fst))
      filter_upwards [Measure.ae_ae_of_ae_compProd h] with w hw
      rw [Kernel.prod_apply] at hw
      filter_upwards [Measure.ae_ae_of_ae_prod hw] with x hx
      change x = e.invFun (∫ y, embeddingReal S y ∂μ.condKernel w)
      have hi : embeddingReal S =ᵐ[μ.condKernel w] fun _ => embeddingReal S x :=
        hx.mono fun y hy => congrArg (embeddingReal S) (Eq.symm hy)
      rw [integral_congr_ae hi, integral_const, probReal_univ, one_smul]
      exact (e.leftInverse_invFun x).symm
    rwa [Measure.disintegrate] at hh
  refine ⟨F, hf, ha, ?_⟩
  change μ = (μ.map Prod.fst).map (fun w => (w, F w))
  rw [Measure.map_map (show Measurable (fun w => (w, F w)) from measurable_id.prodMk hf) measurable_fst]
  exact Measure.map_id.symm.trans (Measure.map_congr (ha.mono fun p hp =>
    Prod.ext rfl hp))

end OMA.Aux_mo_486561

theorem OMA.solution : type_of% @OMA.S_mo_486561.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro W S _ _ _ _ μ ν _ _ hm h
    change ∀ᵐ p ∂(μ.fst ⊗ₘ Kernel.prod μ.condKernel ν.condKernel), p.2.1 = p.2.2 at h
    have he : ⇑μ.condKernel =ᵐ[μ.fst] ⇑ν.condKernel := by
      filter_upwards [Measure.ae_ae_of_ae_compProd h] with w hw
      rw [Kernel.prod_apply] at hw
      exact Measure.fst_prod.symm.trans ((Measure.map_congr
        (show Prod.fst =ᵐ[(μ.condKernel w).prod (ν.condKernel w)] Prod.snd from hw)).trans
          Measure.snd_prod)
    have hh := Measure.compProd_congr he
    rw [Measure.disintegrate μ μ.condKernel, hm, Measure.disintegrate] at hh
    exact hh
  · intro W S _ _ _ _ μ _ h
    obtain ⟨F, hf, ha, hm⟩ := OMA.Aux_mo_486561.strong μ h
    refine ⟨F, hf, ha, hm, ?_⟩
    intro G hg hgμ
    exact ae_of_ae_map (measurable_id.prodMk hg).aemeasurable
      (p := fun p : W × S => p.2 = F p.1) (hgμ ▸ ha : ∀ᵐ p ∂μ.fst.map
        (fun w => (w, G w)), p.2 = F p.1)
  · intro W E _ _ _ _ _ _ _ μ _ h
    exact OMA.Aux_mo_486561.strong μ h
