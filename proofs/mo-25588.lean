import OMAStatements.S_mo_25588
import Mathlib
open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_25588.main := by
  let X : Cat.{0,0} := Cat.of (Discrete PUnit.{1})
  have hs0 : ∀ (a b : Discrete PUnit.{1}) (f g : a ⟶ b), f = g := by
    intro a b f g
    exact Subsingleton.elim (α := ULift (PLift (a.as = b.as))) f g
  have hs : ∀ (a b : X) (f g : a ⟶ b), f = g := hs0
  refine ⟨X, X, 𝟭 X, 𝟭 X, ⟨Adjunction.id⟩, (Adjunction.id (C := X)).toMonad, 𝟙 _, ?_⟩
  intro T' q
  refine ⟨⟨q, fun x => hs _ _ _ _, fun x => hs _ _ _ _⟩, ?_, ?_⟩
  · ext x; exact hs _ _ _ _
  · intro t ht; ext x; exact hs _ _ _ _
