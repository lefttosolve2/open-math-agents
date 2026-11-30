import OMAStatements.S_oeis_a346063
import Mathlib

/-!
Reduction of oeis-a346063: split reach-1 at the first index vs later indices.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a346063_R1

open OMA.S_oeis_a346063

def H1 : Prop := ∃ i : ℕ, a^[i] 1 = 1

def H2 : Prop := ∀ k : ℕ, 2 ≤ k → ∃ i : ℕ, a^[i] k = 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346063.main := by
  intro h1 h2 k hk
  rcases Nat.eq_or_lt_of_le hk with h | h
  · subst h; exact h1
  · exact h2 k h

end OMA.R_oeis_a346063_R1
