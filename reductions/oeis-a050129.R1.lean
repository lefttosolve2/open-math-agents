import OMAStatements.S_oeis_a050129
import Mathlib

/-! # Reduction oeis-a050129.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a050129_R1

open OMA.S_oeis_a050129

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 100 → (∃ k : ℕ, 0 < k ∧ value k = n ∧ (∀ j, 0 < j → value j = n → k ≤ j) ∧ (2*k = n ∨ k = n+1 ∨ k = 2*n+2 ∨ k = 2*n+3 ∨ k = 4*n+3 ∨ k = 4*n+5))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 1 < n → (∃ k : ℕ, 0 < k ∧ value k = n ∧ (∀ j, 0 < j → value j = n → k ≤ j) ∧ (2*k = n ∨ k = n+1 ∨ k = 2*n+2 ∨ k = 2*n+3 ∨ k = 4*n+3 ∨ k = 4*n+5))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a050129.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a050129_R1
