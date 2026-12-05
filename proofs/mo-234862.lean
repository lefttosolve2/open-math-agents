import OMAStatements.S_mo_234862
import Mathlib
def adj234862 {V : Type*} (R : V → V → Prop) : V ⊕ V → V ⊕ V → Prop
  | .inl i, .inr j => R i j
  | .inr j, .inl i => R i j
  | _, _ => False

theorem OMA.solution : type_of% @OMA.S_mo_234862.main := by
  intro V
  refine ⟨{ toFun := fun G i j => G.val.Adj (.inl i) (.inr j),
            invFun := fun R => ⟨{ Adj := adj234862 R,
                                  symm := ?_,
                                  loopless := ?_ }, fun i j h => h, fun i j h => h⟩,
            left_inv := ?_, right_inv := ?_ }, fun G i j => Iff.rfl⟩
  · refine ⟨fun x y h => ?_⟩
    rcases x with i | i <;> rcases y with j | j <;> exact h
  · refine ⟨fun x h => ?_⟩
    rcases x with i | i <;> exact h
  · intro G
    apply Subtype.ext
    ext x y
    rcases x with i | i <;> rcases y with j | j
    · exact ⟨False.elim, G.prop.1 i j⟩
    · exact Iff.rfl
    · exact SimpleGraph.adj_comm G.val (.inl j) (.inr i)
    · exact ⟨False.elim, G.prop.2 i j⟩
  · intro R
    rfl
