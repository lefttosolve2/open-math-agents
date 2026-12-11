import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Infinite Euler-Product & Rational Telescoping Majorant on `∑ 1 / (e φ(e))`

Reduces `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2` (`50,000 < n`) to:
* `H1`: Unconditional bound for ALL `D : ℕ` to `∞`:
  `∑_{1 ≤ e ≤ D, Odd e, Squarefree e} 1 / (e φ(e))
     ≤ if D ≤ 66 then 1289 / 1000 else if D ≤ 91 then 1291 / 1000 else 131 / 100`,
* `H2`: Pure `Real.log` majorant `(1/4) P_bound(D) (log D)² + 9/20 ≤ (1/20) (log n)²`
  and classical scalar PNT bound `|Chebyshev.theta n - n| ≤ (5/6) n / (log n)²`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ D : ℕ,
    (∑ e ∈ (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e),
      1 / ((e : ℝ) * (Nat.totient e : ℝ))) ≤
    if D ≤ 66 then (1289 / 1000 : ℝ) else if D ≤ 91 then (1291 / 1000 : ℝ) else (131 / 100 : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n →
    (1 / 4 : ℝ) *
      (if Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 66 then (1289 / 1000 : ℝ)
        else if Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) ≤ 91 then (1291 / 1000 : ℝ)
        else (131 / 100 : ℝ)) *
      (Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ)) ^ 2 + (9 / 20 : ℝ) ≤
      (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ∧
    |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ (5 / 6 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro heul hpnt n hn
  obtain ⟨hW, hT⟩ := hpnt n hn
  refine ⟨?_, hT⟩
  set D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  have h1 := heul D
  have hsq_nn : 0 ≤ (Real.log (D : ℝ)) ^ 2 := sq_nonneg _
  have hmul :
      (1 / 4 : ℝ) *
        (∑ e ∈ (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e),
          1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
        (Real.log (D : ℝ)) ^ 2 ≤
      (1 / 4 : ℝ) *
        (if D ≤ 66 then (1289 / 1000 : ℝ) else if D ≤ 91 then (1291 / 1000 : ℝ) else (131 / 100 : ℝ)) *
        (Real.log (D : ℝ)) ^ 2 := by
    nlinarith
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
