import OMAStatements.S_mo_234862

open OMA.S_mo_234862

namespace OMA.X_mo_234862

private def crossGraph {V : Type*} (R : V → V → Prop) : Bipartite V where
  val :=
    { Adj := fun
        | .inl i, .inr j => R i j
        | .inr j, .inl i => R i j
        | _, _ => False
      symm := ⟨by intro a b h; cases a <;> cases b <;> exact h⟩
      loopless := ⟨by intro a; cases a <;> exact id⟩ }
  property := ⟨fun _ _ => id, fun _ _ => id⟩

end OMA.X_mo_234862

open OMA.X_mo_234862 in
theorem OMA.solution : type_of% @OMA.S_mo_234862.main := by
  intro V
  let e : Bipartite V ≃ (V → V → Prop) :=
    { toFun := fun G i j => G.val.Adj (.inl i) (.inr j)
      invFun := crossGraph
      left_inv := by
        intro G
        apply Subtype.ext
        ext a b
        cases a with
        | inl i =>
          cases b with
          | inl j => exact (iff_false_intro (G.property.1 i j)).symm
          | inr j => rfl
        | inr j =>
          cases b with
          | inl i =>
            change G.val.Adj (.inl i) (.inr j) ↔ G.val.Adj (.inr j) (.inl i)
            exact ⟨fun h => h.symm, fun h => h.symm⟩
          | inr i => exact (iff_false_intro (G.property.2 j i)).symm
      right_inv := by intro R; rfl }
  exact ⟨e, fun G i j => Iff.rfl⟩
