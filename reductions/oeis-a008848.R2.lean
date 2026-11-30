import OMAStatements.S_oeis_a008848
import Mathlib

/-!
Reduction of oeis-a008848: split Karttunen's three set-equality conjectures.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a008848_R2

open ArithmeticFunction
open OMA.S_oeis_a008848

def H1 : Prop := {x : ℕ | IsTerm x ∧ IsPrimePow x} = {81}

def H2 : Prop := {x : ℕ | IsTerm x ∧ IsPrimePow (sigma 1 x)} = {81, 400}

def H3 : Prop := {x : ℕ | IsTerm x ∧ IsTerm (sigma 1 x)} = {1}

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a008848.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a008848_R2
