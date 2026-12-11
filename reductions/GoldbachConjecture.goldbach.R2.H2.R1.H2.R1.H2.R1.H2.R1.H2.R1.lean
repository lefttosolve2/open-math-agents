import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Calculus-Free Telescoping Majorant on Inner Odd Divisor Quotients (`f ≤ D / e`)

Reduces `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2.R1.H2` (`50,000 < n`) to:
* `H1`: Unconditional telescoping bound for ALL `1 ≤ e ≤ D`:
  `∑_{1 ≤ f ≤ D / e, Odd f} (log e + log f) / f ≤ (1/4) (log D)² - (1/4) (log e)² + log e + 3/20`,
* `H2`: 1D convergent `1 / (e φ(e))` Euler-totient sum bound `≤ (1/20) (log n)²` (`ratio ≤ 0.9943`)
  and classical scalar PNT bound `|Chebyshev.theta n - n| ≤ (5/6) n / (log n)²`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (D e : ℕ), 1 ≤ e → e ≤ D →
    (∑ f ∈ (Finset.Icc 1 (D / e)).filter Odd,
      (Real.log (e : ℝ) + Real.log (f : ℝ)) / (f : ℝ)) ≤
    (1 / 4 : ℝ) * (Real.log (D : ℝ)) ^ 2 - (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 +
      Real.log (e : ℝ) + (3 / 20 : ℝ)

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n →
    (∑ e ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun e => Odd e ∧ Squarefree e),
      (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
        ((1 / 4 : ℝ) * (Real.log (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) : ℝ)) ^ 2 -
          (1 / 4 : ℝ) * (Real.log (e : ℝ)) ^ 2 + Real.log (e : ℝ) + (3 / 20 : ℝ))) ≤
      (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ∧
    |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ (5 / 6 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro htel h1d n hn
  obtain ⟨hW, hT⟩ := h1d n hn
  refine ⟨?_, hT⟩
  set D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
  refine (Finset.sum_le_sum fun e he => ?_).trans hW
  simp only [Finset.mem_filter, Finset.mem_Icc] at he
  exact mul_le_mul_of_nonneg_left (htel D e he.1.1 he.1.2) (by positivity)

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
