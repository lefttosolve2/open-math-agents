import OMAStatements.S_mo_140950

/-! Countably many constant tests detect the residual, using a dense vector set or
an evaluation-open Lindelof cover of its separable almost-everywhere dual range.
Uses: maximumtag, MathOverflow140950/comment363940; the repository formalization;
Mathlib separable ae ranges, Lindelof subcovers, Lp constants and measurable null hulls. -/
open MeasureTheory Set Filter TopologicalSpace Topology
open scoped Topology
namespace Residual
lemma weak_zero {V:Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (μ:Measure ℝ) (R:ℝ→V→L[ℝ]ℝ)
    (hreg:SeparableSpace V ∨ AEStronglyMeasurable R μ)
    (hz:∀ v:V,∀ᵐ t ∂μ,R t v=0) : ∀ᵐ t ∂μ,R t=0 := by
  classical
  rcases hreg with hV|hR
  · letI:SeparableSpace V:=hV
    obtain ⟨D,hD,hDense⟩:=TopologicalSpace.exists_countable_dense V
    letI:Countable D:=hD.to_subtype
    have ha:∀ᵐ t ∂μ,∀ v:D,R t (v:V)=0 := ae_all_iff.mpr (fun v=>hz (v:V))
    filter_upwards [ha] with t ht
    have heq:(R t:V→ℝ)=(fun _=>0) :=
      (R t).continuous.ext_on hDense continuous_const (fun v hv=>ht ⟨v,hv⟩)
    ext v
    exact congrFun heq v
  · obtain ⟨S,hS,hRange⟩:=hR.isSeparable_ae_range
    letI:SeparableSpace S:=hS.separableSpace
    letI:SecondCountableTopology S:=inferInstance
    let U:V→Set S:=fun v=>{F|F.1 v ≠ 0}
    have hU:∀ v,IsOpen (U v) := by
      intro v
      exact isOpen_ne.preimage (show Continuous (fun F:S=>F.1 v) by fun_prop)
    have hCov:{F:S|F.1 ≠ 0}⊆⋃ v:V,U v := by
      intro F hF
      simp only [mem_iUnion,U,mem_setOf_eq]
      by_contra hn
      push_neg at hn
      apply hF
      ext v
      exact hn v
    obtain ⟨D,hD,hCover⟩:=(HereditarilyLindelofSpace.isLindelof {F:S|F.1 ≠ 0}).elim_countable_subcover U hU hCov
    letI:Countable D:=hD.to_subtype
    have ha:∀ᵐ t ∂μ,∀ v:D,R t (v:V)=0 := ae_all_iff.mpr (fun v=>hz (v:V))
    filter_upwards [hRange,ha] with t ht hzero
    by_contra hne
    have hmem:(⟨R t,ht⟩:S)∈{F:S|F.1 ≠ 0}:=hne
    have hh:=hCover hmem
    rcases mem_iUnion.mp hh with ⟨v,hv⟩
    rcases mem_iUnion.mp hv with ⟨hvD,hv⟩
    exact hv (hzero ⟨v,hvD⟩)
lemma whole : ∀ (V:Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (T:ℝ) (R:ℝ→V→L[ℝ]ℝ),
    let μ:=volume.restrict (Icc 0 T)
    (SeparableSpace V ∨ AEStronglyMeasurable R μ) →
    ((∀ v:ℝ→V,MemLp v 2 μ → ∀ᵐ t ∂μ,R t (v t)=0) ↔
      ∃ N:Set ℝ,MeasurableSet N ∧ μ N=0 ∧ ∀ t∉N,∀ v:V,R t v=0) := by
  intro V _ _ T R μ hreg
  constructor
  · intro hall
    have hc:∀ v:V,∀ᵐ t ∂μ,R t v=0:=fun v=>hall (fun _=>v) (memLp_const v)
    have hz:=weak_zero μ R hreg hc
    obtain ⟨N,hsub,hN,hμN⟩:=exists_measurable_superset_of_null (ae_iff.mp hz)
    refine ⟨N,hN,hμN,?_⟩
    intro t ht v
    have hr:R t=0:=by
      by_contra hn
      exact ht (hsub hn)
    simp only [hr,ContinuousLinearMap.zero_apply]
  · rintro ⟨N,hN,hμN,hval⟩ v hv
    have hout:∀ᵐ t ∂μ,t∉N := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_mem_eq] using hμN
    filter_upwards [hout] with t ht
    exact hval t ht (v t)
end Residual

theorem OMA.solution : type_of% @OMA.S_mo_140950.main := by
  exact Residual.whole
