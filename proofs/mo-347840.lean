import OMAStatements.S_mo_347840

open ContinuousMap

namespace OMA.X_mo_347840

private theorem nondiscrete (Y : Type) [TopologicalSpace Y] [PreconnectedSpace Y]
    [Nontrivial Y] : ¬ DiscreteTopology Y := by
  intro h
  letI := h
  have hs : Subsingleton Y := PreconnectedSpace.trivial_of_discrete
  letI := hs
  obtain ⟨x,y,hxy⟩ := exists_pair_ne Y
  exact hxy (hs.elim x y)

end OMA.X_mo_347840

open OMA.X_mo_347840

theorem OMA.solution : type_of% @OMA.S_mo_347840.main := by
  refine ⟨ℝ × ℝ, ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, nondiscrete _, nondiscrete _, ?_⟩
  let f : C(ℝ × ℝ, ℝ) := ⟨Prod.fst, continuous_fst⟩
  let s : C(ℝ, ℝ × ℝ) := ⟨fun t => (t,0), continuous_id.prodMk continuous_const⟩
  refine ⟨f, ?_⟩
  intro X _ _ _ K hK
  have hs : Function.LeftInverse (fun h : C(ℝ × ℝ, X) => h.comp s)
      (fun g : C(ℝ, X) => g.comp f) := by
    intro g
    ext t
    rfl
  exact (hs.isClosedEmbedding (continuous_precomp s) (continuous_precomp f)).isCompact_preimage hK
