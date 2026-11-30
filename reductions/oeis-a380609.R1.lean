import OMAStatements.S_oeis_a380609
import Mathlib

/-!
Reduction of oeis-a380609: split reach-3 at the prime 2 vs odd primes.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a380609_R1

open OMA.S_oeis_a380609

def H1 : Prop := ∃ k : ℕ, f^[k] 2 = 3

def H2 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ k : ℕ, f^[k] p = 3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a380609.main := by
  intro h2 ho p hp
  by_cases h : p = 2
  · subst h; exact h2
  · exact ho p hp h

end OMA.R_oeis_a380609_R1
