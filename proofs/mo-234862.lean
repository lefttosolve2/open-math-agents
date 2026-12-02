import OMAStatements.S_mo_234862
import Mathlib

/-- graph from a relation -/
def OMA.S234862aux (V : Type*) (R : V → V → Prop) : OMA.S_mo_234862.Bipartite V :=
  ⟨{ Adj := fun x y => match x, y with
        | .inl i, .inr j => R i j
        | .inr j, .inl i => R i j
        | _, _ => False
     symm := ⟨by
       intro x y h
       rcases x with x | x <;> rcases y with y | y <;> simp_all⟩
     loopless := ⟨by
       intro x h
       rcases x with x | x <;> simp_all⟩ }, by
    refine ⟨fun i j h => ?_, fun i j h => ?_⟩ <;> exact h⟩

theorem OMA.solution : type_of% @OMA.S_mo_234862.main := by
  intro V
  refine ⟨{ toFun := fun G i j => G.val.Adj (.inl i) (.inr j)
            invFun := OMA.S234862aux V
            left_inv := ?_
            right_inv := ?_ }, fun G i j => Iff.rfl⟩
  · intro G
    apply Subtype.ext
    ext x y
    rcases x with x | x <;> rcases y with y | y
    · simp only [OMA.S234862aux]
      exact ⟨fun h => h.elim, fun h => (G.2.1 x y h).elim⟩
    · rfl
    · exact ⟨fun h => SimpleGraph.Adj.symm (G := G.val) h, fun h => h.symm⟩
    · simp only [OMA.S234862aux]
      exact ⟨fun h => h.elim, fun h => (G.2.2 x y h).elim⟩
  · intro R
    rfl
