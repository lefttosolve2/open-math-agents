import OMAStatements.S_mo_256621

namespace Sol256621
open OMA.S_mo_256621

theorem cl_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E →ₗ.[ℝ] E) : f.IsClosable ∧ f.closure = f := by
  have hc : f.IsClosed := Submodule.closed_of_finiteDimensional _
  refine ⟨hc.isClosable, LinearPMap.eq_of_eq_graph ?_⟩
  rw [← hc.isClosable.graph_closure_eq_closure_graph, hc.submodule_topologicalClosure_eq]

theorem sol :
    ∃ T : ℝ →L[ℝ] Target, Function.Injective T ∧
      T.adjoint.comp T = ContinuousLinearMap.id ℝ ℝ ∧
      EssentiallySelfAdjoint ((T.adjoint.comp T).toPMap ⊤) ∧
      ¬ EssentiallySelfAdjoint ((T.comp T.adjoint).toPMap T.toLinearMap.range) := by
  set v : Target := WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))
  have h2 : (ContinuousLinearMap.toSpanSingleton ℝ v).adjoint.comp
      (ContinuousLinearMap.toSpanSingleton ℝ v) = ContinuousLinearMap.id ℝ ℝ := by
    rw [ContinuousLinearMap.adjoint_toSpanSingleton]
    ext
    simp [v]
  refine ⟨ContinuousLinearMap.toSpanSingleton ℝ v, ?_, h2, ?_, ?_⟩
  · intro x y hxy
    have := congrArg (ContinuousLinearMap.toSpanSingleton ℝ v).adjoint hxy
    simpa using (congrArg (fun f => f x) h2).symm.trans (this.trans (congrArg (fun f => f y) h2))
  · rw [h2]
    obtain ⟨h1, h3⟩ := cl_eq ((ContinuousLinearMap.id ℝ ℝ).toPMap ⊤)
    refine ⟨h1, ?_⟩
    rw [h3, LinearPMap.isSelfAdjoint_def]
    have := ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense
      (ContinuousLinearMap.id ℝ ℝ) (p := ⊤) (by simp)
    rw [this, ContinuousLinearMap.adjoint_id]
  · rintro ⟨h1, h3⟩
    rw [(cl_eq _).2] at h3
    have hd := h3.dense_domain
    simp only [LinearMap.toPMap_domain] at hd
    have hcl : IsClosed (((ContinuousLinearMap.toSpanSingleton ℝ v).toLinearMap.range : Submodule ℝ Target) : Set Target) :=
      Submodule.closed_of_finiteDimensional _
    have huniv := hd.closure_eq
    rw [hcl.closure_eq] at huniv
    have hmem : (WithLp.toLp 2 ((0 : ℝ), (1 : ℝ)) : Target) ∈ (Set.univ : Set Target) := trivial
    rw [← huniv] at hmem
    obtain ⟨x, hx⟩ := hmem
    have := congrArg (fun w : Target => w.ofLp.2) hx
    simp [v] at this

end Sol256621

theorem OMA.solution : type_of% @OMA.S_mo_256621.main := Sol256621.sol
