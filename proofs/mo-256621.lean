import OMAStatements.S_mo_256621
import Mathlib

theorem OMA.aux_closable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ.[ℝ] E) : A.IsClosable ∧ A.closure = A := by
  have hcl : A.IsClosed := Submodule.closed_of_finiteDimensional A.graph
  have hc : A.IsClosable := hcl.isClosable
  refine ⟨hc, ?_⟩
  apply LinearPMap.eq_of_eq_graph
  rw [← hc.graph_closure_eq_closure_graph]
  exact hcl.submodule_topologicalClosure_eq

theorem OMA.solution : type_of% @OMA.S_mo_256621.main := by
  obtain ⟨T, hT⟩ : ∃ T : ℝ →L[ℝ] OMA.S_mo_256621.Target, ∀ x, T x = WithLp.toLp 2 (x, 0) :=
    ⟨(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ ℝ ℝ), fun x => rfl⟩
  have hTT : T.adjoint.comp T = ContinuousLinearMap.id ℝ ℝ := by
    have := (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).mp (fun x => by
      rw [hT, WithLp.prod_norm_eq_of_L2]; simp [Real.sqrt_sq_eq_abs])
    exact this
  refine ⟨T, ?_, hTT, ?_, ?_⟩
  · intro x y hxy
    rw [hT, hT] at hxy
    simpa using hxy
  · rw [hTT]
    obtain ⟨hc, hcl⟩ := OMA.aux_closable ((ContinuousLinearMap.id ℝ ℝ).toPMap ⊤)
    refine ⟨hc, ?_⟩
    rw [hcl, LinearPMap.isSelfAdjoint_def,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense]
    · rw [ContinuousLinearMap.adjoint_id]
    · simp
  · rintro ⟨hc, hsa⟩
    rw [(OMA.aux_closable _).2, LinearPMap.isSelfAdjoint_def] at hsa
    have hdom := congrArg LinearPMap.domain hsa
    have htop : ((T.comp T.adjoint).toPMap T.toLinearMap.range).adjoint.domain = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      rw [LinearPMap.mem_adjoint_domain_iff]
      exact LinearMap.continuous_of_finiteDimensional _
    rw [htop] at hdom
    have hmem : (WithLp.toLp 2 (0, 1) : OMA.S_mo_256621.Target) ∈ T.toLinearMap.range := by
      have h2 : T.toLinearMap.range = ⊤ := hdom.symm
      rw [h2]
      trivial
    obtain ⟨x, hx⟩ := hmem
    have hx' : T x = WithLp.toLp 2 (0, 1) := hx
    rw [hT] at hx'
    simp at hx'
