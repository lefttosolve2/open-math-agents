import Mathlib

/-!
# The Dwork–Kontsevich sequence (OEIS A131658)

Source: https://oeis.org/A131658
Credit: @treybeathard-jpg

Krattenthaler and Rivoal, *On the integrality of the Taylor coefficients of
mirror maps, II*, https://arxiv.org/abs/0907.2578, Theorem 2, Remarks 2
and §9 (Theorem 4 in the earlier https://arxiv.org/abs/0709.1432).
For k = 1 their equations (1.1) and (1.2) give F = A and G = N B.
Thus (q/z)^(1/(N u)) is exp(B/(u A)). Their Theorem 2 proves integrality
at the candidate index. They conjecture its unconditional maximality in §9
and derive maximality assuming v_p(H_N - 1) < 4 for every prime p and N ≥ 2.

The displayed OEIS entry starts with 1 at N = 1. At that index B is zero
and every positive root index gives the constant series 1, so the maximum
characterization starts at N = 2, as in the paper.
-/

namespace OMA.S_oeis_a131658

/-- The coefficient of degree j of A_N. -/
def weight (N j : ℕ) : ℚ :=
  ((N * j).factorial : ℚ) / (j.factorial : ℚ) ^ N

noncomputable def seriesA (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk (weight N)

noncomputable def seriesB (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun j => weight N j * (harmonic (N * j) - harmonic j)

/-- Formal exponential of B_N / (u A_N). Its argument has constant term zero. -/
noncomputable def rootSeries (N u : ℕ) : PowerSeries ℚ :=
  PowerSeries.subst ((u : ℚ)⁻¹ • (seriesB N * (seriesA N)⁻¹)) (PowerSeries.exp ℚ)

def integralIndices (N : ℕ) : Set ℕ :=
  {u | 0 < u ∧ ∀ j : ℕ, ∃ z : ℤ, PowerSeries.coeff j (rootSeries N u) = (z : ℚ)}

/-- The correction in (1.13). The product only uses primes p. -/
def primeCap (N p : ℕ) : ℤ :=
  if 3 ≤ padicValRat p (harmonic (p - 1)) ∨
      N ≡ 1 [MOD p] ∨ (N + 1) ≡ 0 [MOD p] then 3 else 2

/-- The exponents in Ω_N may be negative, so this product is rational. -/
noncomputable def omegaFactor (N : ℕ) : ℚ :=
  ∏ p ∈ (Finset.range (N + 1)).filter Nat.Prime,
    (p : ℚ) ^ min (primeCap N p) (padicValRat p (harmonic N - 1))

theorem main : ∀ N : ℕ, 2 ≤ N →
    ∃ u : ℕ, IsGreatest (integralIndices N) u ∧
      (u : ℚ) = (N.factorial : ℚ) * omegaFactor N := by
  sorry

end OMA.S_oeis_a131658
