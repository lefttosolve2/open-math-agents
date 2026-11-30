import OMAStatements.S_oeis_a282342
import Mathlib

/-!
Reduction of oeis-a282342: split the digit-sum-of-prime claim by residue of n mod 3.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a282342_R1

open OMA.S_oeis_a282342

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n % 3 = 1 → hasPrimeDigitSum n

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → n % 3 = 2 → hasPrimeDigitSum n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a282342.main := by
  intro h1 h2 n hn h3
  have : n % 3 = 1 ∨ n % 3 = 2 := by
    have := Nat.mod_lt n (by decide : 0 < 3)
    omega
  rcases this with h | h
  · exact h1 n hn h
  · exact h2 n hn h

end OMA.R_oeis_a282342_R1
