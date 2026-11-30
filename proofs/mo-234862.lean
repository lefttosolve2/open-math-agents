import OMAStatements.S_mo_234862

open OMA.S_mo_234862

theorem OMA.solution : type_of% @OMA.S_mo_234862.main := by
  intro V
  let adj (R : V → V → Prop) : V ⊕ V → V ⊕ V → Prop
    | .inl i, .inr j => R i j
    | .inr j, .inl i => R i j
    | _, _ => False
  let graph (R : V → V → Prop) : Bipartite V :=
    ⟨{ Adj := adj R
       symm := ⟨by intro x y; cases x <;> cases y <;> exact id⟩
       loopless := ⟨by intro x; cases x <;> exact id⟩ },
      ⟨fun _ _ => id, fun _ _ => id⟩⟩
  refine ⟨⟨fun G i j => G.val.Adj (.inl i) (.inr j), graph, ?_, ?_⟩,
    fun _ _ _ => Iff.rfl⟩
  · intro G
    apply Subtype.ext
    apply SimpleGraph.ext
    funext x y
    apply propext
    cases x with
    | inl i =>
      cases y with
      | inl j => exact iff_of_false id (G.property.1 i j)
      | inr j => exact Iff.rfl
    | inr i =>
      cases y with
      | inl j => exact ⟨G.val.adj_symm, G.val.adj_symm⟩
      | inr j => exact iff_of_false id (G.property.2 i j)
  · intro R
    rfl
