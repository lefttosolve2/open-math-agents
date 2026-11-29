import OMAStatements.S_oeis_a008366
import Mathlib

/-! # Reduction oeis-a008366.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a008366_R1

open OMA.S_oeis_a008366

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → n ≤ 100 → (((n ∣ ∑ k ∈ Finset.Icc 1 n, k ^ 10 ∧ n ∣ ∑ k ∈ Finset.Icc 1 n, k ^ 12) ↔ 17 ≤ Nat.minFac n))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → 1 < n → (((n ∣ ∑ k ∈ Finset.Icc 1 n, k ^ 10 ∧ n ∣ ∑ k ∈ Finset.Icc 1 n, k ^ 12) ↔ 17 ≤ Nat.minFac n))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a008366.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a008366_R1
