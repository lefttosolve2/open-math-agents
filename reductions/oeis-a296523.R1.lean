import OMAStatements.S_oeis_a296523
import Mathlib

/-!
Reduction of oeis-a296523: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a296523_R1

open OMA.S_oeis_a296523

def H1 : Prop := ∀ n : ℕ, 0 < n → Even n → (0 < a n ∧ (a n = 1 → (∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 4 ^ k * 3 ∨ n = 4 ^ k * 7) ∨
      (∃ k : ℕ, k ≤ 3 ∧ n = 4 ^ k * 47) ∨
      (∃ k s : ℕ, k ≤ 2 ∧ s ∈ ({15, 23, 31, 39, 71} : Finset ℕ) ∧ n = 4 ^ k * s) ∨
      (∃ k t : ℕ, k ≤ 1 ∧ t ∈ ({87, 111, 119, 159, 191, 311} : Finset ℕ) ∧
      n = 4 ^ k * t)))

def H2 : Prop := ∀ n : ℕ, 0 < n → Odd n → (0 < a n ∧ (a n = 1 → (∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 4 ^ k * 3 ∨ n = 4 ^ k * 7) ∨
      (∃ k : ℕ, k ≤ 3 ∧ n = 4 ^ k * 47) ∨
      (∃ k s : ℕ, k ≤ 2 ∧ s ∈ ({15, 23, 31, 39, 71} : Finset ℕ) ∧ n = 4 ^ k * s) ∨
      (∃ k t : ℕ, k ≤ 1 ∧ t ∈ ({87, 111, 119, 159, 191, 311} : Finset ℕ) ∧
      n = 4 ^ k * t)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a296523.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a296523_R1
