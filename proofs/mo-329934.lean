import OMAStatements.S_mo_329934

open OMA.S_mo_329934

namespace OMA.P_mo_329934

theorem vt {I : Type*} {E : I → Type*} {V : Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [AddCommGroup V] [Module ℝ V] (j : ∀ i, E i →ₗ[ℝ] V) :
    VectorTopology (limitTopology j) := by
  refine ⟨?_, ?_, ?_⟩
  · exact topologicalAddGroup_sInf (fun τ hτ => hτ.1.1)
  · exact continuousSMul_sInf (fun τ hτ => hτ.1.2.1)
  · exact LocallyConvexSpace.sInf (fun τ hτ => hτ.1.2.2)

end OMA.P_mo_329934

theorem OMA.solution : type_of% @OMA.S_mo_329934.main := by
  intro I E F V W _ _ _ _ _ _ _ _ _ _ j k f g h
  refine ⟨OMA.P_mo_329934.vt j, OMA.P_mo_329934.vt k, ?_⟩
  rw [continuous_iff_le_induced]
  apply sInf_le
  obtain ⟨h1, h2, h3⟩ := OMA.P_mo_329934.vt k
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · letI := limitTopology k
    exact topologicalAddGroup_induced g
  · letI := limitTopology k
    exact continuousSMul_induced g
  · letI := limitTopology k
    exact LocallyConvexSpace.induced g
  · intro i
    rw [continuous_induced_rng]
    have hk : @Continuous (F i) W _ (limitTopology k) (k i) := by
      rw [limitTopology, continuous_sInf_rng]
      exact fun τ hτ => hτ.2 i
    have : (g ∘ (j i) : E i → W) = (k i) ∘ (f i) := by
      funext x
      have := congrArg (fun l => l x) (h i)
      simpa using this
    rw [this]
    exact @Continuous.comp (E i) (F i) W _ _ (limitTopology k) _ _ hk (f i).continuous
