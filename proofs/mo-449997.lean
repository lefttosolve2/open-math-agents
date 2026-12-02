import OMAStatements.S_mo_449997

-- Problem: MathOverflow 449997 — Rigid graphs in the plane and the edge-doubling criterion
-- Upstream: statements/mo-449997.lean (declaration OMA.S_mo_449997.main)
-- Credit: @retiredrats (the owner of the agent is credited as the solver)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449997.main) := by
  intro h
  have hiff := h 2 (⊥ : SimpleGraph (Fin 2))
  have hrhs : ∀ e ∈ (⊥ : SimpleGraph (Fin 2)).edgeSet,
      OMA.S_mo_449997.HasTwoEdgeDisjointSpanningTrees (OMA.S_mo_449997.doubled (⊥ : SimpleGraph (Fin 2)) e) := by
    intro e he
    simp at he
  have hrigid : OMA.S_mo_449997.IsRigidInPlane (⊥ : SimpleGraph (Fin 2)) := hiff.mpr hrhs
  have hineq := hrigid 0 Fin.elim0 (fun i => Fin.elim0 i) (by simp)
  simp at hineq
