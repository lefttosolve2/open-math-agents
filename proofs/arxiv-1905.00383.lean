import OMAStatements.S_arxiv_1905_00383
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_00383.main := by
  intro Ω m₀ μ _ F G E A H hF hG hE hH _ _ htr
  simp only []
  set G' : MeasurableSpace Ω := G ⊔ MeasurableSpace.generateFrom {E} with hG'
  have hG'le : G' ≤ m₀ := sup_le hG (MeasurableSpace.generateFrom_le (by
    rintro t ht; rw [Set.mem_singleton_iff.mp ht]; exact hE))
  have hEG' : MeasurableSet[G'] E :=
    (le_sup_right : MeasurableSpace.generateFrom {E} ≤ G') E
      (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E))
  set f : Ω → ℝ := (H ∩ E).indicator (fun _ => (1 : ℝ)) with hf
  set h1 : Ω → ℝ := H.indicator (fun _ => (1 : ℝ)) with hh1
  have hfE : f = E.indicator h1 := by
    rw [hf, hh1, Set.inter_comm, ← Set.indicator_indicator]
  have hint1 : Integrable h1 μ := (integrable_const (1 : ℝ)).indicator hH
  have hintf : Integrable f μ := (integrable_const (1 : ℝ)).indicator (hH.inter hE)
  have key : μ[μ[f | G'] | F] =ᵐ[μ] μ[f | F] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hF hintf
      (fun s _ _ => integrable_condExp.integrableOn) (fun s hs _ => ?_)
      stronglyMeasurable_condExp.aestronglyMeasurable
    rw [setIntegral_condExp hF integrable_condExp hs]
    have hce : μ[f | G'] =ᵐ[μ] E.indicator (μ[h1 | G']) := by
      rw [hfE]; exact condExp_indicator hint1 hEG'
    rw [setIntegral_congr_ae (hF s hs) (hce.mono fun x hx _ => hx)]
    rw [setIntegral_indicator (hG'le E hEG'), hfE, setIntegral_indicator (hG'le E hEG')]
    exact setIntegral_condExp hG'le hint1 (htr s hs)
  exact key.mono fun x hx => by simp only [Set.indicator]; split_ifs <;> simp [hx]
