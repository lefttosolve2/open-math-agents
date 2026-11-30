import Mathlib

/-!
# Gamma function at positive integers

Source: https://arxiv.org/abs/2610.34546, Theorem 4.5.

At every positive integer, the gamma function equals the preceding factorial.
-/

namespace OMA.S_arxiv_2610_34546

theorem main : ∀ n : ℕ, 0 < n → Real.Gamma n = (Nat.factorial (n - 1) : ℝ) := by
  sorry

end OMA.S_arxiv_2610_34546