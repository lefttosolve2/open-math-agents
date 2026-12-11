import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Final Closure of the Euler-Totient Sieve-Weight Majorant to Pure Chebyshev PNT

Reduces `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` (`50,000 < n`) to:
* `H1`: Complete unconditional totient-weight bound for ALL `n > 50,000` to `∞`:
  `(1/4) P_bound(D) (log D)² + 9/20 ≤ (1/20) (log n)²`,
* `H2`: Pure classical Chebyshev Prime Number Theorem `|Chebyshev.theta n - n| ≤ (5/6) n / (log n)²`
  (zero sieve weights, zero totients, zero divisor sums remaining).
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n →
    (1 / 4 : ℝ) *
      (if Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 66 then (1289 / 1000 : ℝ)
        else if Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 91 then (1291 / 1000 : ℝ)
        else (131 / 100 : ℝ)) *
      (Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ)) ^ 2 + (9 / 20 : ℝ) ≤
      (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n →
    |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ (5 / 6 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hW hT n hn
  exact ⟨hW n hn, hT n hn⟩

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
