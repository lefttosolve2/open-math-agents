import OMAStatements.S_oeis_a047788
import Mathlib

/-! # Reduction oeis-a047788.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a047788_R1

open OMA.S_oeis_a047788

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, n ≤ 100 → (Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, chi3 (k + 1) / ((k + 1 : ℝ) ^ (2 * n + 1))) Filter.atTop (nhds ((a n : ℝ) / (b n : ℝ) * (2 * Real.pi) ^ (2 * n + 1) / (((2 * n).factorial : ℝ) * (3 : ℝ) ^ ((2 * n : ℝ) + 3 / 2)))))

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (Filter.Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, chi3 (k + 1) / ((k + 1 : ℝ) ^ (2 * n + 1))) Filter.atTop (nhds ((a n : ℝ) / (b n : ℝ) * (2 * Real.pi) ^ (2 * n + 1) / (((2 * n).factorial : ℝ) * (3 : ℝ) ^ ((2 * n : ℝ) + 3 / 2)))))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a047788.main := by
  intro h1 h2 n
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n (by omega)
  · exact h2 n (by omega)
end OMA.R_oeis_a047788_R1
