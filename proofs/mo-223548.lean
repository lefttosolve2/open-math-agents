import OMAStatements.S_mo_223548
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_223548.main := by
  intro m V _
  classical
  refine ⟨fun v => (v.1 : ℕ), ?_, ?_⟩
  · intro u v h e
    have h' : u.1 ≠ v.1 := by simpa [SimpleGraph.completeMultipartiteGraph] using h
    exact h' (Fin.ext e)
  · intro κ' hκ' k T hT
    let g : ℕ → ℕ := fun c =>
      if h : ∃ v : (i : Fin m) × V i, κ' v = c then ((Classical.choose h).1 : ℕ) else 0
    refine ⟨T.image g, (Finset.card_image_le).trans hT, ?_⟩
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    refine Finset.mem_image.2 ⟨κ' v, hv, ?_⟩
    have h : ∃ w : (i : Fin m) × V i, κ' w = κ' v := ⟨v, rfl⟩
    simp only [g, dif_pos h]
    by_contra hne
    have hadj : (SimpleGraph.completeMultipartiteGraph V).Adj (Classical.choose h) v := by
      have h' : (Classical.choose h).1 ≠ v.1 := fun e => hne (by rw [e])
      simpa [SimpleGraph.completeMultipartiteGraph] using h'
    exact hκ' _ _ hadj (Classical.choose_spec h)
