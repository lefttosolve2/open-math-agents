import OMAStatements.S_oeis_a068073
import Mathlib

/-! # Reduction oeis-a068073.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a068073_R1

open OMA.S_oeis_a068073

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → ((a n : ℂ) = ∑ _k ∈ Finset.range (n + 1), Complex.exp (Complex.I * Real.pi * ((a000120 (a001045 n) : ℂ) - (a001045 (a000120 n) : ℂ))))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → ((a n : ℂ) = ∑ _k ∈ Finset.range (n + 1), Complex.exp (Complex.I * Real.pi * ((a000120 (a001045 n) : ℂ) - (a001045 (a000120 n) : ℂ))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a068073.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a068073_R1
