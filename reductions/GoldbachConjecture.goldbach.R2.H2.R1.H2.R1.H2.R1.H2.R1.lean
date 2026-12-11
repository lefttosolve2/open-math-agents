import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Fubini Divisor Swap (`d = e * f`) on the Euler-Totient Sieve Weight (`50,000 < n`)

Reduces `GoldbachConjecture.goldbach.R2.H2.R1.H2.R1.H2.R1.H2` (`50,000 < n`) to:
* `H1`: Unconditional Fubini divisor swap over `d = e * f` (`Odd e`, `Squarefree e`, `Odd f`, `e * f ≤ D`):
  `(∑_{3 ≤ d ≤ D, Odd d, Squarefree d} (log d / d) * ∑_{e ∣ d} 1 / φ(e)) ≤
     ∑_{1 ≤ e ≤ D, Odd e, Squarefree e} (1 / (e * φ(e))) *
       ∑_{1 ≤ f ≤ D / e, Odd f} (log e + log f) / f`,
* `H2`: Elementary telescoping majorant `≤ (1 / 20) * (log n)²` (`ratio ≤ 0.9929` for all `n > 50,000`)
  and unconditional PNT bound `|Chebyshev.theta n - n| ≤ (5 / 6) * n / (log n)²`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ D : ℕ,
    (∑ d ∈ (Finset.Icc 3 D).filter (fun d => Odd d ∧ Squarefree d),
      (Real.log (d : ℝ) / (d : ℝ)) * (∑ e ∈ d.divisors, 1 / (Nat.totient e : ℝ))) ≤
    ∑ e ∈ (Finset.Icc 1 D).filter (fun e => Odd e ∧ Squarefree e),
      (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
        (∑ f ∈ (Finset.Icc 1 (D / e)).filter Odd,
          (Real.log (e : ℝ) + Real.log (f : ℝ)) / (f : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 50000 < n →
    (∑ e ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).filter (fun e => Odd e ∧ Squarefree e),
      (1 / ((e : ℝ) * (Nat.totient e : ℝ))) *
        (∑ f ∈ (Finset.Icc 1 (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) / e)).filter Odd,
          (Real.log (e : ℝ) + Real.log (f : ℝ)) / (f : ℝ))) ≤
      (1 / 20 : ℝ) * (Real.log (n : ℝ)) ^ 2 ∧
    |Chebyshev.theta (n : ℝ) - (n : ℝ)| ≤ (5 / 6 : ℝ) * (n : ℝ) / (Real.log (n : ℝ)) ^ 2

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro hfub hpnt n hn
  obtain ⟨hW, hT⟩ := hpnt n hn
  exact ⟨(hfub (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)))).trans hW, hT⟩

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H2_R1_H2_R1_H2_R1
