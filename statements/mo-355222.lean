import Mathlib

/-!
The question asks how the Bolzano-Weierstrass theorem fares when the length of sequences is
replaced by other cardinals. This file states the classical case of countable sequences of reals:
every bounded real sequence has a convergent subsequence.

Source: https://mathoverflow.net/questions/355222
-/

namespace OMA.S_mo_355222

/-- Bolzano-Weierstrass: a bounded real sequence has a convergent subsequence. -/
theorem main : ∀ x : ℕ → ℝ, (∃ C : ℝ, ∀ n, |x n| ≤ C) →
    ∃ a : ℝ, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Filter.Tendsto (x ∘ φ) Filter.atTop (nhds a) := by
  sorry

end OMA.S_mo_355222
