import OMAStatements.S_mo_329934

open OMA.S_mo_329934

private theorem validLimit {I : Type*} {E : I → Type*} {V : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [AddCommGroup V] [Module ℝ V] (j : ∀ i, E i →ₗ[ℝ] V) :
    VectorTopology (limitTopology j) ∧
      ∀ i, @Continuous (E i) V _ (limitTopology j) (j i) := by
  refine ⟨?_, fun i => continuous_sInf_rng.mpr fun τ hτ => hτ.2 i⟩
  exact ⟨topologicalAddGroup_sInf fun τ hτ => hτ.1.1,
    continuousSMul_sInf fun τ hτ => hτ.1.2.1,
    LocallyConvexSpace.sInf fun τ hτ => hτ.1.2.2⟩

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g h
  refine ⟨(validLimit j).1, (validLimit k).1, ?_⟩
  let τW : TopologicalSpace W := limitTopology k
  let := (validLimit k).1.1
  let := (validLimit k).1.2.1
  let := (validLimit k).1.2.2
  apply continuous_iff_le_induced.mpr
  apply sInf_le
  refine ⟨⟨topologicalAddGroup_induced g, continuousSMul_induced g,
    LocallyConvexSpace.induced g⟩, fun i => continuous_induced_rng.mpr ?_⟩
  change @Continuous (E i) W _ τW (g.comp (j i))
  rw [h i]
  exact ((validLimit k).2 i).comp (f i).continuous
