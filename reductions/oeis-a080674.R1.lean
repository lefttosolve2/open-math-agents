import OMAStatements.S_oeis_a080674
import Mathlib

/-! # Reduction oeis-a080674.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a080674_R1

open OMA.S_oeis_a080674

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (((Finset.range (10 ^ n)).filter fun m : ℕ => m ≠ 0 ∧ ∀ d ∈ Nat.digits 10 m, d ∉ ({0, 1, 2, 3, 4, 5} : Finset ℕ)).card = 4 * (4 ^ n - 1) / 3)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (((Finset.range (10 ^ n)).filter fun m : ℕ => m ≠ 0 ∧ ∀ d ∈ Nat.digits 10 m, d ∉ ({0, 1, 2, 3, 4, 5} : Finset ℕ)).card = 4 * (4 ^ n - 1) / 3)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a080674.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a080674_R1
