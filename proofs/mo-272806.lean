import OMAStatements.S_mo_272806
import Mathlib

open OMA.S_mo_272806
open MeasureTheory ProbabilityTheory unitInterval

theorem OMA.solution : type_of% @OMA.S_mo_272806.main := by
  intro V _ H p
  set u : Set (Sym2 V) := Sym2.diagSetᶜ \ H.edgeSet with hu
  let g : Set (Sym2 V) → SimpleGraph V := fun S => SimpleGraph.fromEdgeSet (H.edgeSet ∪ S)
  have hU : Measurable (fun S : Set (Sym2 V) => H.edgeSet ∪ S) :=
    measurable_set_iff.2 fun e => by simp only [Set.mem_union]; fun_prop
  have hg : Measurable g := SimpleGraph.measurable_fromEdgeSet.comp hU
  have hk : Measurable (fun G : SimpleGraph V => G.edgeSet \ H.edgeSet) :=
    measurable_set_iff.2 fun e => by
      simp only [Set.mem_diff]
      exact ((measurable_set_mem e).comp SimpleGraph.measurable_edgeSet).and measurable_const
  refine ⟨(setBernoulli u p).map g, Measure.isProbabilityMeasure_map hg.aemeasurable, ?_, ?_⟩
  · have hset : MeasurableSet {G : SimpleGraph V | H ≤ G} := by
      have : {G : SimpleGraph V | H ≤ G} = {G | ∀ e ∈ H.edgeSet, e ∈ G.edgeSet} := by
        ext G
        simp only [Set.mem_setOf_eq]
        exact SimpleGraph.edgeSet_subset_edgeSet.symm
      rw [this]
      exact measurableSet_setOfPred.2 (Measurable.forall fun e => Measurable.imp measurable_const
        ((measurable_set_mem e).comp SimpleGraph.measurable_edgeSet))
    rw [MeasureTheory.ae_map_iff hg.aemeasurable hset]
    exact ae_of_all _ fun S => by
      simp only [g]
      rw [← SimpleGraph.edgeSet_subset_edgeSet, SimpleGraph.edgeSet_fromEdgeSet]
      intro e he
      exact ⟨Or.inl he, fun hd => (SimpleGraph.not_isDiag_of_mem_edgeSet H he) hd⟩
  · rw [Measure.map_map hk hg]
    conv_rhs => rw [← Measure.map_id (μ := setBernoulli u p)]
    refine Measure.map_congr ?_
    filter_upwards [setBernoulli_ae_subset] with S hS
    simp only [Function.comp_apply, g, id, SimpleGraph.edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_diff, Set.mem_union, Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨h1 | h1, -⟩, h2⟩
      · exact absurd h1 h2
      · exact h1
    · intro he
      have := hS he
      simp only [hu, Set.mem_diff, Set.mem_compl_iff] at this
      exact ⟨⟨Or.inr he, this.1⟩, this.2⟩
