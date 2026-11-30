import OMAStatements.S_oeis_a300396
import Mathlib

/-!
Reduction of oeis-a300396: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a300396_R1

open OMA.S_oeis_a300396

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → (0 < a n ∧ (a n = 1 → n ∈ ({5, 13, 25, 29, 59, 61, 79, 91, 95, 101, 103, 1315} : Finset ℕ) ∨
      (∃ k : ℕ, 0 < k ∧ n = 2 ^ k) ∨
      (∃ k m : ℕ, m ∈ ({3, 5, 7, 11, 15, 19, 23, 887} : Finset ℕ) ∧
      n = 2 ^ (2 * k + 1) * m)))

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → (0 < a n ∧ (a n = 1 → n ∈ ({5, 13, 25, 29, 59, 61, 79, 91, 95, 101, 103, 1315} : Finset ℕ) ∨
      (∃ k : ℕ, 0 < k ∧ n = 2 ^ k) ∨
      (∃ k m : ℕ, m ∈ ({3, 5, 7, 11, 15, 19, 23, 887} : Finset ℕ) ∧
      n = 2 ^ (2 * k + 1) * m)))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300396.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a300396_R1
