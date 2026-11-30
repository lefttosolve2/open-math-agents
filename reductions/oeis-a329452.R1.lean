import OMAStatements.S_oeis_a329452
import Mathlib

/-!
Reduction of oeis-a329452: split bijectivity into injectivity and surjectivity.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a329452_R1

open OMA.S_oeis_a329452

def H1 : Prop := Function.Injective a

def H2 : Prop := Function.Surjective a

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a329452.main := by
  intro hi hs
  exact ⟨hi, hs⟩

end OMA.R_oeis_a329452_R1
