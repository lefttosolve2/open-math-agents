import OMAStatements.S_oeis_a235703
import Mathlib

/-!
Reduction of oeis-a235703: split positivity and uniqueness parts of the conjecture.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a235703_R1

open OMA.S_oeis_a235703

def H1 : Prop := ∀ n : ℕ, 3 < n → 0 < a n

def H2 : Prop := ∀ n : ℕ, a n = 1 → n ∈ ({4, 30, 83} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a235703.main := by
  intro hpos huniq n hn
  exact ⟨fun h3 => hpos n h3, fun h1 => huniq n h1⟩

end OMA.R_oeis_a235703_R1
