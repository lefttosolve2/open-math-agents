import OMAReductions.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exact Hardy–Littlewood Singular-Series Recombination in the Parity Barrier

Reduces `GoldbachConjecture.goldbach.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2` (`50,000 < n`, `Even n`) to:
* `H1`: Exact Landau–Buchstab recombination identity (`D ≤ n`, `Even n`):
  `∑_{q ∈ Q} (log q / (q - 1)) ∑_{D/q < r ≤ n/q} μ(r) / φ(r)
     = ∑_{q ∈ Q} (log q / (q - 1)) ∑_{1 ≤ r ≤ n/q} μ(r) / φ(r)
       + ∑_{3 ≤ d ≤ D, Squarefree d, Coprime d n} μ(d) * (log d / φ(d))`,
* `H2`: Exact Hardy–Littlewood singular-series Goldbach balance + completed Landau tail + AP dispersion.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n), (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
      ∑ r ∈ (Finset.Icc ((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) / q + 1) (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n), (moebius r : ℝ) / (Nat.totient r : ℝ)) =
    (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n), (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
      ∑ r ∈ (Finset.Icc 1 (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n), (moebius r : ℝ) / (Nat.totient r : ℝ)) +
    ∑ d ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Squarefree d ∧ Nat.Coprime d n), (moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n → Even n →
    - ((∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n), Real.log (x : ℝ)) *
        ((∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n), (Real.log (q : ℝ) / ((q : ℝ) - 1)) *
            ∑ r ∈ (Finset.Icc 1 (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n), (moebius r : ℝ) / (Nat.totient r : ℝ)) +
          ∑ d ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun d => Squarefree d ∧ Nat.Coprime d n), (moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ)))) -
      (∑ q ∈ (Finset.Icc 3 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun q => Nat.Prime q ∧ ¬ q ∣ n),
        Real.log (q : ℝ) *
          ∑ r ∈ (Finset.Icc ((Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) / q + 1) (n / q)).filter (fun r => Squarefree r ∧ Nat.Coprime q r ∧ Nat.Coprime r n),
            (moebius r : ℝ) *
              ((∑ x ∈ ((Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)).filter (fun x => q * r ∣ n - x), Real.log (x : ℝ)) -
                (∑ x ∈ (Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n), Real.log (x : ℝ)) / (Nat.totient (q * r) : ℝ))) -
      (∑ x ∈ ((Finset.Icc 1 (n - 2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)).filter (fun x => Nat.Prime (n - x) ∧ Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n - x),
        Real.log (x : ℝ) * Real.log ((n - x : ℕ) : ℝ)) ≤
      (1 : ℝ) / 2 * n

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hrec hbal n hn he
  have hr := hrec n hn he
  have hb := hbal n hn he
  rw [hr]
  exact hb

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
