import OMAStatements.S_oeis_a007917
import Mathlib

/-! # Reduction oeis-a007917.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a007917_R1

open OMA.S_oeis_a007917

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → n ≤ 100 → ((a n : ℤ) = ⌊Real.log (∑ k ∈ Finset.Icc 2 n, Real.exp ((Nat.totient k : ℝ) + 1))⌋)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 2 ≤ n → ((a n : ℤ) = ⌊Real.log (∑ k ∈ Finset.Icc 2 n, Real.exp ((Nat.totient k : ℝ) + 1))⌋)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a007917.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a007917_R1
