import FormalConjectures.WrittenOnTheWallII.Test

open SimpleGraph Walk

theorem OMA.solution : type_of% @WrittenOnTheWallII.Test.C6_girth := by
  simp [girth]
  exact le_antisymm (by grw [egirth_le_length cycleGraph.isCycle_cycle]; simp) <| le_egirth.2 fun a => by
    suffices f : ∀ q : {q | length q < 6}, q.1.edges.Nodup → q.1 = nil by
      intro p h; by_contra l; simp at l; exact h.1.2 (f ⟨p, l⟩ h.1.1.1)
    revert a; decide
