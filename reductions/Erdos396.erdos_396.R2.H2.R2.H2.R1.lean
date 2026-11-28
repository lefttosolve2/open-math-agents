import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2
import Mathlib

/-!
# Shifted-Factor Decomposition and Legendre-Jump Reduction for `R2.H2.R2.H2`

We split `OMA.R_Erdos396_erdos_396_R2_H2_R2.H2` into three steps:
1. `H1`: any prime dividing `n.descFactorial (k + 1)` divides some shifted factor `n - i` (`i ≤ k`).
2. `H2`: any strict Legendre quotient jump `2 * (n / p ^ j) < (2 * n) / p ^ j` forces the
   Kummer remainder inequality `p ^ j ≤ 2 * (n % p ^ j)`.
3. `H3`: complementary bad-set sieve phrased via shifted factors and Legendre quotient jumps.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1

open Finset

/-- Any prime divisor of `n.descFactorial (k + 1)` divides `n - i` for some `i ≤ k`. -/
def H1 : Prop :=
  ∀ n k p : ℕ, p.Prime → p ∣ n.descFactorial (k + 1) → ∃ i ≤ k, p ∣ n - i

/-- A strict Legendre quotient jump `2 * (n / p ^ j) < (2 * n) / p ^ j` forces
`p ^ j ≤ 2 * (n % p ^ j)`. -/
def H2 : Prop :=
  ∀ n p j : ℕ, p.Prime → 1 ≤ j → 2 * (n / p ^ j) < (2 * n) / p ^ j →
    p ^ j ≤ 2 * (n % p ^ j)

/-- Complementary exceptional-set sieve using individual shifted factors and Legendre jumps. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 ≤ B ∧ k < B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ, ∃ E : Finset ℕ, E ⊆ range T ∧
      E.card + (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T ∧
      ∀ t < T, t ∉ E → ∀ p : ℕ, p.Prime → B < p → ∀ i ≤ k,
        p ∣ M * (t + 1) - 1 - i →
        ∃ j : ℕ, 1 ≤ j ∧
          2 * ((M * (t + 1) - 1) / p ^ j) < (2 * (M * (t + 1) - 1)) / p ^ j

theorem main : H1 → H2 → H3 → OMA.R_Erdos396_erdos_396_R2_H2_R2.H2 := by
  intro h1 h2 h3 k
  obtain ⟨B, h2B, hkB, hBM⟩ := h3 k
  refine ⟨B, h2B, hkB, fun M hkM hsmooth => ?_⟩
  obtain ⟨T, E, hET, hEcard, hgood⟩ := hBM M hkM hsmooth
  refine ⟨T, E, hET, hEcard, fun t ht hnotE p hp hBp hdvd => ?_⟩
  obtain ⟨i, hik, hpi⟩ := h1 (M * (t + 1) - 1) k p hp hdvd
  obtain ⟨j, hj1, hjump⟩ := hgood t ht hnotE p hp hBp i hik hpi
  exact ⟨j, hj1, h2 (M * (t + 1) - 1) p j hp hj1 hjump⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1
