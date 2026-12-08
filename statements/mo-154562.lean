import Mathlib

/-!
# Maximizing Renyi entropy for a certain channel

Source: https://mathoverflow.net/questions/154562
Credit: @bufoproover

For every positive integer n and every real order α with 0 < α < 1, let
A^n = (A₁, …, Aₙ) and B^n = (B₁, …, Bₙ) be independent random vectors with
arbitrary laws on {0, 1}^n. The coordinates within either vector need not be
independent. The conjecture is that the Rényi entropy of
(A₁ + B₁, …, Aₙ + Bₙ) is at most n times the order-α Rényi entropy of
[1/4, 1/2, 1/4]. This bound is attained when all 2n input bits are mutually
independent and uniform on {0, 1}. The sums are integer sums, not sums modulo 2.

The source coordinates 1 through n correspond to the indices 0 through n − 1
of `Fin n`. Input words take values in `Fin 2` and output words in `Fin 3`.
Each input law is a nonnegative real mass function of total mass one.
Independence gives mass p(x)q(y) to each input pair, and the mass of an output
word is the sum of these products over pairs with the prescribed coordinatewise
sum. The sums of coordinate values can be taken in ℕ because the bits are
nonnegative.

The statement uses the equivalent power-sum inequality: taking the logarithm
and dividing by 1 − α preserves the order, and the independent uniform inputs
give the nth power of the one-coordinate power sum. A zero mass contributes
zero since α > 0.
-/

namespace OMA.S_mo_154562

open scoped BigOperators

noncomputable def outputMass {n : ℕ} (p q : (Fin n → Fin 2) → ℝ)
    (z : Fin n → Fin 3) : ℝ := by
  classical
  exact ∑ x : Fin n → Fin 2, ∑ y : Fin n → Fin 2,
    if ∀ i : Fin n, (x i).val + (y i).val = (z i).val then p x * q y else 0

theorem main :
    ∀ n : ℕ, 0 < n →
    ∀ α : ℝ, 0 < α → α < 1 →
    ∀ p q : (Fin n → Fin 2) → ℝ,
      (∀ x, 0 ≤ p x) → (∀ y, 0 ≤ q y) →
      (∑ x, p x) = 1 → (∑ y, q y) = 1 →
      (∑ z : Fin n → Fin 3, Real.rpow (outputMass p q z) α) ≤
        (Real.rpow (1 / 4) α + Real.rpow (1 / 2) α + Real.rpow (1 / 4) α) ^ n := by
  sorry

end OMA.S_mo_154562
