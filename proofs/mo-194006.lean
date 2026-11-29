import OMAStatements.S_mo_194006
import Mathlib

/-!
# MO 194006, the case of 2-subsets of a 3-set

All objects are finite (subsets of `Fin 3` and permutations of `Fin 3`), so the statement is
checked by `decide`.
-/

namespace OMA.P194006

theorem main' : ∀ B₁ B₂ : Finset (Fin 3), B₁.card = 2 → B₂.card = 2 →
    ∃ f : Equiv.Perm (Fin 3), B₁.image f = B₂ ∧
      ∀ X : Finset (Fin 3), X ⊆ B₁ → ((B₁ \ X) ∪ X.image f).card = 2 := by
  decide

end OMA.P194006

theorem OMA.solution : type_of% @OMA.S_mo_194006.main := OMA.P194006.main'
