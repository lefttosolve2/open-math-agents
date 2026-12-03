import OMAStatements.S_mo_194567
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_194567.main := by
  intro V _ _ G _ h v
  refine ⟨?_, ?_⟩
  · rw [← h.regular v, ← SimpleGraph.card_neighborSet_eq_degree]
  · intro w
    have h8 := h.of_adj v w.1 w.2
    rw [← h8, ← SimpleGraph.card_neighborSet_eq_degree]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun u => ⟨u.1.1, by
          have h1 := u.1.2
          have h2 := u.2
          simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
            Function.Embedding.coe_subtype] at h1 h2
          rw [SimpleGraph.mem_commonNeighbors]
          exact ⟨h1, h2⟩⟩
        invFun := fun u => ⟨⟨u.1, by
          have h1 := u.2
          rw [SimpleGraph.mem_commonNeighbors] at h1
          exact h1.1⟩, by
          have h1 := u.2
          rw [SimpleGraph.mem_commonNeighbors] at h1
          simp only [SimpleGraph.mem_neighborSet, SimpleGraph.comap_adj,
            Function.Embedding.coe_subtype]
          exact h1.2⟩
        left_inv := fun u => rfl
        right_inv := fun u => rfl }
