import OMAStatements.S_oeis_a386311
import Mathlib

/-!
Reduction of oeis-a386311: split the two components of the (f m) conjecture.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a386311_R1

open OMA.S_oeis_a386311

def H1 : Prop := ∀ m : ℕ, (f m).1 = pr (m + 1)

def H2 : Prop := ∀ m : ℕ, ((f m).2 : ℚ) = A352743 m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a386311.main := by
  intro h1 h2 m
  exact ⟨h1 m, h2 m⟩

end OMA.R_oeis_a386311_R1
