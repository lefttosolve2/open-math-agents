import Mathlib

/-!
# Approximation by binary fractions

Source: https://mathoverflow.net/questions/135887
Credit: @marcusbuffett

The question has two parts.

1. Roth's theorem gives |x - p/q| > c/q^(2+ε) for algebraic irrational x. Can a larger lower
   bound hold for a carefully chosen x? Yes: for the quadratic irrational x = √2 the bound
   c/q^2 holds with c = 1/5.
2. Is there an x with |x - p/2^k| > c/2^k for all integers p and k ≥ 0, for some c > 0?
   Yes: x = 1/3 works with c = 1/4, since 3 never divides 2^k.
-/

namespace OMA.S_mo_135887

theorem main :
    (∃ x : ℝ, IsAlgebraic ℚ x ∧ Irrational x ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p : ℤ, ∀ q : ℕ, 0 < q → c / (q : ℝ) ^ 2 < |x - p / q|) ∧
    (∃ x : ℝ, ∃ c : ℝ, 0 < c ∧ ∀ p : ℤ, ∀ k : ℕ, c / 2 ^ k < |x - p / 2 ^ k|) := by
  sorry

end OMA.S_mo_135887
