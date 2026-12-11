import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1
import Mathlib

/-!
# Bilinear Buchstab Arithmetic-Progression Factorization of the Parity Barrier (`R2.H3.R1.H2.R1.H2`)

Reduces `GoldbachConjecture.goldbach.R2.H3.R1.H2.R1.H2` (`50,000 < n`, `Even n`) to:
* `H1`: Exact 3-way Fubini / divisor-quotient factorization (`d = q * r`, `D / q < r ≤ n / q`, `q * r ∣ n - x`)
  transforming the `(x, d, q ≤ D)` Buchstab sum into the bilinear arithmetic-progression sum over `(q, r, x)`,
* `H2`: Bilinear Buchstab dispersion inequality balanced against explicit Goldbach prime pairs `n - x = q > D`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
      Real.log (x : ℝ) *
        ∑ d ∈ (n - x).divisors.filter
            (fun d => Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < d ∧ Squarefree d),
          ∑ q ∈ d.primeFactors.filter (fun q => q ≤ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))),
            (moebius (d / q) : ℝ) * Real.log (q : ℝ)) =
    ∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
        (fun q => Nat.Prime q ∧ ¬ q ∣ n),
      Real.log (q : ℝ) *
        ∑ r ∈ (Finset.Icc (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) / q + 1) (n / q)).filter
            (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
          (moebius r : ℝ) *
            (∑ x ∈ (Finset.Icc 1 (n - 2)).filter
                (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ q * r ∣ n - x),
              Real.log (x : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    - (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
          (fun q => Nat.Prime q ∧ ¬ q ∣ n),
        Real.log (q : ℝ) *
          ∑ r ∈ (Finset.Icc (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) / q + 1) (n / q)).filter
              (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
            (moebius r : ℝ) *
              (∑ x ∈ (Finset.Icc 1 (n - 2)).filter
                  (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ q * r ∣ n - x),
                Real.log (x : ℝ))) -
      (∑ x ∈ (Finset.Icc 1 (n - 2)).filter
          (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ Nat.Prime (n - x) ∧
            Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n - x),
        Real.log (x : ℝ) * Real.log ((n - x : ℕ) : ℝ)) ≤
      (1 : ℝ) / 2 * n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1.H2 := by
  intro hswap hdisp n hn he
  have hs := hswap n hn he
  have hd := hdisp n hn he
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1
