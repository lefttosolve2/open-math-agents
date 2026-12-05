import OMAStatements.S_mo_256621
import Mathlib

theorem G6_closure_eq_self {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E →ₗ.[ℝ] E) : f.IsClosable ∧ f.closure = f := by
  have hc : f.IsClosed := f.graph.closed_of_finiteDimensional
  refine ⟨hc.isClosable, ?_⟩
  apply LinearPMap.eq_of_eq_graph
  rw [← hc.isClosable.graph_closure_eq_closure_graph]
  exact IsClosed.submodule_topologicalClosure_eq hc

open OMA.S_mo_256621 in
theorem OMA.solution : type_of% @OMA.S_mo_256621.main := by
  let v : Target := WithLp.toLp 2 ((1:ℝ), (0:ℝ))
  have hv : ‖v‖ = 1 := by
    rw [WithLp.prod_norm_eq_of_L2]; simp [v]
  let T : ℝ →L[ℝ] Target := ContinuousLinearMap.toSpanSingleton ℝ v
  have hT : ∀ x, ‖T x‖ = ‖x‖ := by
    intro x; simp [T, ContinuousLinearMap.toSpanSingleton_apply, norm_smul, hv]
  have hTT : T.adjoint.comp T = ContinuousLinearMap.id ℝ ℝ :=
    (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).mp hT
  refine ⟨T, ?_, hTT, ?_, ?_⟩
  · refine (injective_iff_map_eq_zero T).2 fun x hx => ?_
    exact norm_eq_zero.mp (by rw [← hT x, hx, norm_zero])
  · rw [hTT]
    refine ⟨(G6_closure_eq_self _).1, ?_⟩
    rw [(G6_closure_eq_self _).2, LinearPMap.isSelfAdjoint_def,
      ContinuousLinearMap.toPMap_adjoint_eq_adjoint_toPMap_of_dense _ (by simp)]
    rw [ContinuousLinearMap.adjoint_id]
  · rintro ⟨-, hsa⟩
    rw [(G6_closure_eq_self _).2] at hsa
    have hd := hsa.dense_domain
    have hcl : IsClosed ((LinearMap.range T.toLinearMap : Submodule ℝ Target) : Set Target) :=
      Submodule.closed_of_finiteDimensional _
    have huniv : ((LinearMap.range T.toLinearMap : Submodule ℝ Target) : Set Target)
        = Set.univ := by
      rw [← hcl.closure_eq]; exact hd.closure_eq
    have hmem : (WithLp.toLp 2 ((0:ℝ), (1:ℝ)) : Target) ∈
        ((LinearMap.range T.toLinearMap : Submodule ℝ Target) : Set Target) := by
      rw [huniv]; trivial
    obtain ⟨x, hx⟩ := hmem
    have h2 := congrArg (fun z : Target => z.snd) hx
    simp [T, v, ContinuousLinearMap.toSpanSingleton_apply] at h2
