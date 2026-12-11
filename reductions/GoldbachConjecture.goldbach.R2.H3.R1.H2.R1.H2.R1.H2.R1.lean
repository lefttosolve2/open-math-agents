import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1
import Mathlib

/-!
# Arithmetic-Progression Dispersion & Factored Landau–Buchstab Kernel Split (`R2.H3.R1.H2.R1.H2.R1.H2`)

Reduces `GoldbachConjecture.goldbach.R2.H3.R1.H2.R1.H2.R1.H2` (`50,000 < n`, `Even n`) to:
* `H1`: Exact centering & `φ(q * r) = (q - 1) φ(r)` multiplicativity identity separating the
  factored Landau–Buchstab singular kernel from the mean-zero AP dispersion fluctuation,
* `H2`: Combined Landau–Buchstab kernel + bilinear AP dispersion balance against Goldbach prime pairs.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n),
      Real.log (q : ℝ) *
        ∑ r ∈ (Finset.Icc ((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) / q + 1) (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
          (moebius r : ℝ) *
            (∑ x ∈ (Finset.Icc 1 (n - 2)).filter
                (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ q * r ∣ n - x),
              Real.log (x : ℝ))) =
    (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n), Real.log (x : ℝ)) *
      (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n), (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
        ∑ r ∈ (Finset.Icc ((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) / q + 1) (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n), (moebius r : ℝ) / (Nat.totient r : ℝ)) +
    (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n),
      Real.log (q : ℝ) *
        ∑ r ∈ (Finset.Icc ((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) / q + 1) (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
          (moebius r : ℝ) *
            ((∑ x ∈ ((Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)).filter (fun x => q * r ∣ n - x), Real.log (x : ℝ)) -
              (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n), Real.log (x : ℝ)) / (Nat.totient (q * r) : ℝ)))

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    - ((∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n), Real.log (x : ℝ)) *
        (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n), (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
          ∑ r ∈ (Finset.Icc ((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) / q + 1) (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n), (moebius r : ℝ) / (Nat.totient r : ℝ))) -
      (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n),
        Real.log (q : ℝ) *
          ∑ r ∈ (Finset.Icc ((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) / q + 1) (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
            (moebius r : ℝ) *
              ((∑ x ∈ ((Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)).filter (fun x => q * r ∣ n - x), Real.log (x : ℝ)) -
                (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n), Real.log (x : ℝ)) / (Nat.totient (q * r) : ℝ))) -
      (∑ x ∈ ((Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)).filter (fun x => Nat.Prime (n - x) ∧ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n - x),
        Real.log (x : ℝ) * Real.log ((n - x : ℕ) : ℝ)) ≤
      (1 : ℝ) / 2 * n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1.H2 := by
  intro hsplit hbal n hn he
  have hs := hsplit n hn he
  have hb := hbal n hn he
  have hf :
      (Finset.Icc 1 (n - 2)).filter
        (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ Nat.Prime (n - x) ∧
          Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n - x) =
      ((Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)).filter
        (fun x => Nat.Prime (n - x) ∧ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n - x) := by
    ext x; simp only [Finset.mem_filter]; tauto
  rw [hf]
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1
