import Mathlib

/-!
# The ratio Y_n of the question is a correlation coefficient: it lies in [-1, 1]
Source: https://mathoverflow.net/questions/182290

The asker studies `Y_n = A_n / B_n` for the adjacency matrix `X` of a random graph `G(n,p)`
(`A_n`, `B_n` are the literal six-fold sums of the question), and wants to show
`E[A_n/B_n | B_n ≠ 0] = E[A_n]/E[B_n] + o(1)`. A Taylor-expansion argument needs the remainder to be
under control, and the asker notes that `Y_n` is `0/0` with positive probability.

The following theorem is exact and holds for EVERY graph (every sample of `G(n,p)`): writing
`deg i = ∑ j, X i j`,
* `B_n ≥ 0`;
* `|A_n| ≤ B_n`, hence `|Y_n| ≤ 1` whenever `B_n ≠ 0` (`Y_n` is a Pearson correlation of the degrees at
  the two ends of a random edge, i.e. Newman's assortativity coefficient);
* `B_n = 0` exactly when all non-isolated vertices have the same degree, i.e. exactly when
  `Y_n` is undefined (and then also `A_n = 0`).
So `Y_n` is a bounded random variable on the event `B_n ≠ 0`, with an explicit description of the bad
event; the ratio therefore needs no a priori control of the remainder in a Taylor expansion.
-/

namespace OMA.S_mo_182290

/-- degree of vertex `i` in the symmetric 0/1 matrix `X` -/
def deg {n : ℕ} (X : Fin n → Fin n → ℝ) (i : Fin n) : ℝ := ∑ j, X i j

/-- the numerator `A_n` of the question -/
def numer {n : ℕ} (X : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, X i j * X i a * X b j * X c d) -
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, X i j * X i k * X a b * X a c

/-- the denominator `B_n` of the question -/
def denom {n : ℕ} (X : Fin n → Fin n → ℝ) : ℝ :=
  (∑ i, ∑ j, ∑ a, ∑ b, ∑ c, ∑ d, X i j * X i a * X i b * X c d) -
    ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, ∑ c, X i j * X i k * X a b * X a c

theorem main : ∀ (n : ℕ) (X : Fin n → Fin n → ℝ),
    (∀ i j, X i j = X j i) → (∀ i j, X i j = 0 ∨ X i j = 1) → (∀ i, X i i = 0) →
    0 ≤ denom X ∧ |numer X| ≤ denom X ∧
    (denom X = 0 ↔ ∀ i j, 0 < deg X i → 0 < deg X j → deg X i = deg X j) := by
  sorry

end OMA.S_mo_182290
