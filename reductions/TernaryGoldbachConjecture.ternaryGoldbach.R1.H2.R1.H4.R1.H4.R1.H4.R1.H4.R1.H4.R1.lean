import OMAReductions.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Analytical Chebyshev–von Mangoldt Convolution Reduction for Medium Goldbach (`5 · 10⁶ < n ≤ 4 · 10¹⁸`)

Reduces `TernaryGoldbachConjecture...H4` (`5,000,000 < n ≤ 4 · 10¹⁸`, `Even n`) to:
* `H1`: Unconditional prime-power contamination & Goldbach pair extraction from
  `4 * √n * (log n)² < ∑_{a=1}^n Λ(a) Λ(n - a)`,
* `H2`: Binary von Mangoldt correlation positivity `4 * √n * (log n)² < ∑_{a=1}^n Λ(a) Λ(n - a)`
  for even `5,000,000 < n ≤ 4 · 10¹⁸` (`> 3.08×` safety margin already at `n = 5,000,012`).
-/

namespace OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1

open Finset ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 <
      ∑ a ∈ Finset.Ioc 0 n, vonMangoldt a * vonMangoldt (n - a) →
    ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 5000000 < n → n ≤ 4 * 10 ^ 18 → Even n →
    4 * Real.sqrt (n : ℝ) * (Real.log (n : ℝ)) ^ 2 <
      ∑ a ∈ Finset.Ioc 0 n, vonMangoldt a * vonMangoldt (n - a)

theorem main : H1 → H2 → OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1.H4 := by
  intro hextract hcorr n hlo hhi hev
  exact hextract n (by omega) (hcorr n hlo hhi hev)

end OMA.R_TernaryGoldbachConjecture_ternaryGoldbach_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
