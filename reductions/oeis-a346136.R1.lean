import OMAStatements.S_oeis_a346136
import Mathlib

/-!
Reduction of oeis-a346136: split termination of the A346063 iteration
at the first prime vs all later primes.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a346136_R1

open OMA.S_oeis_a346136

def H1 : Prop := ∃ k : ℕ, step^[k] (prime 1) ≤ 2

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, step^[k] (prime n) ≤ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a346136.main := by
  intro h1 h2 n hn
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst h; exact h1
  · exact h2 n h

end OMA.R_oeis_a346136_R1
