import OMAStatements.S_oeis_a003603
import Mathlib

/-! # Reduction oeis-a003603.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a003603_R1

open OMA.S_oeis_a003603
open Real

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ((row n : ℤ) = |⌊(n : ℝ) / goldenRatio⌋ - ⌊(n : ℝ) * (1 / goldenRatio + 1 / (-goldenRatio) ^ (col n + 1))⌋|)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 1 ≤ n → ((row n : ℤ) = |⌊(n : ℝ) / goldenRatio⌋ - ⌊(n : ℝ) * (1 / goldenRatio + 1 / (-goldenRatio) ^ (col n + 1))⌋|)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a003603.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a003603_R1
