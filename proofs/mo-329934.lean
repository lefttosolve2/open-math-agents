import OMAStatements.S_mo_329934

open OMA.S_mo_329934

namespace OMA.X_mo_329934

theorem vecInf {V : Type*} [AddCommGroup V] [Module ℝ V] {T : Set (TopologicalSpace V)}
    (H : ∀ t ∈ T, VectorTopology t) : VectorTopology (sInf T) := by
  exact ⟨topologicalAddGroup_sInf fun t ht => (H t ht).1,
    continuousSMul_sInf fun t ht => (H t ht).2.1,
    LocallyConvexSpace.sInf fun t ht => (H t ht).2.2⟩

end OMA.X_mo_329934

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g h
  have hj : VectorTopology (limitTopology j) := OMA.X_mo_329934.vecInf fun _ ht => ht.1
  have hk : VectorTopology (limitTopology k) := OMA.X_mo_329934.vecInf fun _ ht => ht.1
  refine ⟨hj,hk,?_⟩
  letI : TopologicalSpace W := limitTopology k
  letI : IsTopologicalAddGroup W := hk.1
  letI : ContinuousSMul ℝ W := hk.2.1
  letI : LocallyConvexSpace ℝ W := hk.2.2
  have hki (i : I) : Continuous (k i) := continuous_sInf_rng.mpr fun _ ht => ht.2 i
  let t : TopologicalSpace V := (limitTopology k).induced g
  have ht : VectorTopology t := by
    refine ⟨?_, continuousSMul_induced g, LocallyConvexSpace.induced g⟩
    letI : TopologicalSpace V := t
    have hg : Topology.IsInducing (g : V → W) := ⟨rfl⟩
    exact { toContinuousAdd := continuousAdd_induced g, toContinuousNeg := hg.continuousNeg (map_neg g) }
  have htj (i : I) : @Continuous (E i) V _ t (j i) := by
    apply continuous_induced_rng.mpr
    have hh := (hki i).comp (f i).continuous
    exact ((congrArg (fun m : E i →ₗ[ℝ] W => Continuous m) (h i))).mpr hh
  exact continuous_sInf_dom (show t ∈ _ from ⟨ht,htj⟩) continuous_induced_dom
