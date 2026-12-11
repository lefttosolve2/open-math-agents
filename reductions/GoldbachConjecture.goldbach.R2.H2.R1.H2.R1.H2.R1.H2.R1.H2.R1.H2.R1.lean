import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Exact Elimination of Sub-Leading `log e` Terms in the Euler-Totient Sieve Series

Reduces `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2` (`50,000 < n`) to:
* `H1`: Unconditional bound for ALL `D : ℕ`:
  `∑_{e ∈ E(D)} (1 / (e φ(e))) * ((1/4) (log D)² - (1/4) (log e)² + log e + 3/20)
     ≤ (1/4) * (∑_{e ∈ E(D)} 1 / (e φ(e))) * (log D)² + 9/20`,
* `H2`: Pure Euler-product majorant `(1/4) P(D) (log D)² + 9/20 ≤ (1/20) (log n)²`
  and classical scalar PNT bound `|Chebyshev.theta n - n| ≤ (5/6) n / (log n)²`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ D : ℕ,
    (∑ e ∈ (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e),
      (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
        ((1 / 4 : ℝ) * (Real.log (D : ℝ)) ^ 2 -
          (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ))) ≤
    (1 / 4 : ℝ) *
      (∑ e ∈ (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e),
        1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
      (Real.log (D : ℝ)) ^ 2 + (9 / 20 : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n →
    (1 / 4 : ℝ) *
      (∑ e ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter
          (fun e => Odd e ∧ Squarefree e),
        1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
      (Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ)) ^ 2 + (9 / 20 : ℝ) ≤
      (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ∧
    |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ (5 / 6 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hconst hpnt n hn
  obtain ⟨hW, hT⟩ := hpnt n hn
  exact ⟨(hconst (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).trans hW, hT⟩

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
