import OMAStatements.S_mo_194567

namespace OMA.P_mo_194567
open OMA.S_mo_194567

theorem solution : ∀ (V : Type*) [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.IsSRGWith 76 30 8 14 →
    ∀ v : V, Fintype.card (G.neighborSet v) = 30 ∧
      ∀ w : G.neighborSet v, (G.induce (G.neighborSet v)).degree w = 8 := by
  intro V _ _ G _ hSRG v
  have hcard : Fintype.card (G.neighborSet v) = 30 := by
    rw [SimpleGraph.card_neighborSet_eq_degree]
    exact hSRG.regular v
  refine ⟨hcard, fun w => ?_⟩
  have hcommon : Fintype.card (G.commonNeighbors v w.val) = 8 := hSRG.of_adj v w.val w.prop
  rw [← hcommon, ← SimpleGraph.card_neighborSet_eq_degree]
  refine Fintype.card_congr {
    toFun := fun u => ⟨u.val.val, u.val.prop, u.prop⟩
    invFun := fun u => ⟨⟨u.val, u.prop.1⟩, u.prop.2⟩
    left_inv := fun u => by ext; rfl
    right_inv := fun u => by ext; rfl
  }

end OMA.P_mo_194567

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := OMA.P_mo_194567.solution
