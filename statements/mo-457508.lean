import Mathlib

/-!
The question asks about F(s) = Σ_{n ≥ 1} Hₙ / nˢ, the Dirichlet series of the harmonic numbers
Hₙ = 1 + 1/2 + ⋯ + 1/n, and states that its abscissa of convergence is 1. This file states the
convergence half of that claim for real s: F(s) converges for every s > 1 (the n = 0 term is 0).

Source: https://mathoverflow.net/questions/457508
-/

namespace OMA.S_mo_457508

/-- For every real s > 1, the series Σ Hₙ / nˢ converges. -/
theorem main : ∀ s : ℝ, 1 < s → Summable (fun n : ℕ => (harmonic n : ℝ) / (n : ℝ) ^ s) := by
  sorry

end OMA.S_mo_457508
