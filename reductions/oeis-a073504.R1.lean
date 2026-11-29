import OMAStatements.S_oeis_a073504
import Mathlib

/-! # Reduction oeis-a073504.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a073504_R1

open OMA.S_oeis_a073504

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 100 → (∃ v : ℤ, 3 * v = 2 * ((n : ℤ) - digitSum n) ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → term n k = v)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 0 < n → (∃ v : ℤ, 3 * v = 2 * ((n : ℤ) - digitSum n) ∧ ∃ K : ℕ, ∀ k : ℕ, K ≤ k → term n k = v)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a073504.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a073504_R1
