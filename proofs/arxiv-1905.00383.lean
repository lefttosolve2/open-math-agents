import OMAStatements.S_arxiv_1905_00383
import Mathlib

-- Proof against a statement another account has sent (pull request 149853); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1905_00383.main)`.

open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  intro Ω m0 μ _ F G E A H hF hG hE hH _ _ hS f
  have hG' : G ⊔ MeasurableSpace.generateFrom {E} ≤ m0 :=
    sup_le hG (MeasurableSpace.generateFrom_le (by
      intro t ht
      rw [Set.mem_singleton_iff] at ht
      rw [ht]
      exact hE))
  have hEG' : MeasurableSet[G ⊔ MeasurableSpace.generateFrom {E}] E :=
    (le_sup_right : MeasurableSpace.generateFrom {E} ≤ G ⊔ MeasurableSpace.generateFrom {E}) _
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E))
  have h1H : Integrable (H.indicator fun _ => (1 : ℝ)) μ := (integrable_const 1).indicator hH
  have hfint : Integrable f μ := (integrable_const 1).indicator (hH.inter hE)
  have hf_eq : f = E.indicator (H.indicator fun _ => (1 : ℝ)) := by
    show (H ∩ E).indicator (fun _ => (1 : ℝ)) = _
    rw [Set.indicator_indicator, Set.inter_comm]
  have hc : μ[f | G ⊔ MeasurableSpace.generateFrom {E}] =ᵐ[μ]
      E.indicator (μ[H.indicator (fun _ => (1 : ℝ)) | G ⊔ MeasurableSpace.generateFrom {E}]) := by
    rw [hf_eq]
    exact condExp_indicator h1H hEG'
  have main : μ[μ[f | G ⊔ MeasurableSpace.generateFrom {E}] | F] =ᵐ[μ] μ[f | F] := by
    apply ae_eq_condExp_of_forall_setIntegral_eq hF hfint
    · intro s _ _
      exact integrable_condExp.integrableOn
    · intro s hs _
      rw [setIntegral_condExp hF integrable_condExp hs]
      rw [integral_congr_ae (ae_restrict_of_ae hc)]
      rw [setIntegral_indicator hE]
      rw [setIntegral_condExp hG' h1H (hS s hs)]
      rw [hf_eq, setIntegral_indicator hE]
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  filter_upwards [main] with x hx
  simp only [Set.indicator, hx]
