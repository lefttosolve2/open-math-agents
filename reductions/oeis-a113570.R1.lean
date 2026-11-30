import OMAStatements.S_oeis_a113570
import Mathlib

/-!
Reduction of oeis-a113570: split the prime-power characterization by parity of k.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a113570_R1

open OMA.S_oeis_a113570

def H1 : Prop := ∀ k : ℕ, 1 ≤ k → Even k → f k = k →
    k = 1 ∨ k = 2 ∨ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ k = p ^ e

def H2 : Prop := ∀ k : ℕ, 1 ≤ k → Odd k → f k = k →
    k = 1 ∨ k = 2 ∨ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ k = p ^ e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113570.main := by
  intro he ho k hk hf
  rcases Nat.even_or_odd k with h | h
  · exact he k hk h hf
  · exact ho k hk h hf

end OMA.R_oeis_a113570_R1
