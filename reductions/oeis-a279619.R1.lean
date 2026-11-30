import OMAStatements.S_oeis_a279619
import Mathlib

/-!
Reduction of oeis-a279619: split the p-adic valuation claim by parity of n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a279619_R1

open OMA.S_oeis_a279619

def H1 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → Even n → p.Prime → (p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
    ∃ z : ℤ, a n - ((Nat.digits p n).map a).prod = (p : ℚ) * (z : ℚ)

def H2 : Prop :=
  ∀ n p : ℕ, 1 ≤ n → Odd n → p.Prime → (p % 7 = 0 ∨ p % 7 = 1 ∨ p % 7 = 2 ∨ p % 7 = 4) →
    ∃ z : ℤ, a n - ((Nat.digits p n).map a).prod = (p : ℚ) * (z : ℚ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279619.main := by
  intro he ho n p hn hp h7
  rcases Nat.even_or_odd n with h | h
  · exact he n p hn h hp h7
  · exact ho n p hn h hp h7

end OMA.R_oeis_a279619_R1
