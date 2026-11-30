import OMAStatements.S_oeis_a334194
import Mathlib

/-!
Reduction of oeis-a334194: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a334194_R1

open OMA.S_oeis_a334194

def H1 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 7 → n ≠ 23 → Even n → ∀ p q : ℕ, p.Prime → q.Prime → p < n → n < q → (∀ m : ℕ, p < m → m < n → ¬ m.Prime) → (∀ m : ℕ, n < m → m < q → ¬ m.Prime) → (n - p) * (q - n) < n

def H2 : Prop := ∀ n : ℕ, 3 ≤ n → n ≠ 7 → n ≠ 23 → Odd n → ∀ p q : ℕ, p.Prime → q.Prime → p < n → n < q → (∀ m : ℕ, p < m → m < n → ¬ m.Prime) → (∀ m : ℕ, n < m → m < q → ¬ m.Prime) → (n - p) * (q - n) < n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a334194.main := by
  intro he ho n h0 h1 h2
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h1 h2 h
  · exact ho n h0 h1 h2 h

end OMA.R_oeis_a334194_R1
