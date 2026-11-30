import OMAStatements.S_oeis_a232898
import Mathlib

/-!
Reduction of oeis-a232898: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a232898_R1

open OMA.S_oeis_a232898

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → ∃ m : ℕ, 0 < m ∧ 2 * m ≤ n ^ 2 + 6 ∧
    ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k + k) % n = r

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → ∃ m : ℕ, 0 < m ∧ 2 * m ≤ n ^ 2 + 6 ∧
    ∀ r : ℕ, r < n → ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧ (Nat.centralBinom k + k) % n = r

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a232898.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a232898_R1
