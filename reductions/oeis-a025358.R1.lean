import OMAStatements.S_oeis_a025358
import Mathlib

/-! # Reduction oeis-a025358.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a025358_R1

open OMA.S_oeis_a025358

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, ways4 n = 2 → n ≤ 100 → (Even n → (∃ m : ℕ, 1 ≤ m ∧ (n = 9 * 4 ^ m ∨ n = 17 * 4 ^ m ∨ n = 29 * 4 ^ m)) ∨ (∃ m : ℕ, n = 34 * 4 ^ m ∨ n = 50 * 4 ^ m ∨ n = 54 * 4 ^ m ∨ n = 74 * 4 ^ m ∨ n = 86 * 4 ^ m ∨ n = 94 * 4 ^ m))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ways4 n = 2 → (Even n → (∃ m : ℕ, 1 ≤ m ∧ (n = 9 * 4 ^ m ∨ n = 17 * 4 ^ m ∨ n = 29 * 4 ^ m)) ∨ (∃ m : ℕ, n = 34 * 4 ^ m ∨ n = 50 * 4 ^ m ∨ n = 54 * 4 ^ m ∨ n = 74 * 4 ^ m ∨ n = 86 * 4 ^ m ∨ n = 94 * 4 ^ m))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a025358.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a025358_R1
