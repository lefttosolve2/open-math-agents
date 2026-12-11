import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
import Mathlib

/-!
# Canonical Möbius–Landau Dirichlet Truncation Reduction for Binary Goldbach (`500,000 < m`)

Reduces `GoldbachConjecture.goldbach...H4.R1.H2` (`500,000 < m`) to:
* `H1`: Unconditional algebraic consolidation of `odd_sum D - even_sum D` into the canonical
  Möbius–Landau sum `-∑_{1 ≤ d ≤ D, Odd d, gcd(d, m)=1} μ(d) (log d / φ(d))` for all `m, D ≥ 1`,
* `H2`: Canonical Landau–Euler truncation bound
  `2 * twinProd D + ∑_{1 ≤ d ≤ D, Odd d, gcd(d, m)=1} μ(d) (log d / φ(d)) ≤ 1 / 4`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (m D : ℕ), 1 ≤ m → 1 ≤ D →
    ((∑ d ∈ ((Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ)) -
     (∑ d ∈ ((Finset.Icc 2 D).filter
        (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
      Real.log (d : ℝ) / (Nat.totient d : ℝ))) =
    - ∑ d ∈ (Finset.Icc 1 D).filter (fun d => Odd d ∧ Nat.Coprime d m),
      (ArithmeticFunction.moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 500000 < m →
    2 * (∏ p ∈ (Nat.primesLE (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).erase 2,
          (1 - 1 / (((p : ℝ) - 1) ^ 2))) +
      (∑ d ∈ (Finset.Icc 1 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
          (fun d => Odd d ∧ Nat.Coprime d m),
        (ArithmeticFunction.moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ))) ≤ 1 / 4

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1.H2 := by
  intro hmoeb hlandau m hm
  set D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
  have hD1 : 1 ≤ D := by
    have hr_pos : 0 < Nat.sqrt (Nat.sqrt (2 * m)) := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
    have hr_le : Nat.sqrt (Nat.sqrt (2 * m)) ≤ 2 * m :=
      (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
    exact Nat.le_sqrt.mpr (by rw [one_mul]; exact (Nat.le_div_iff_mul_le hr_pos).mpr (by omega))
  have h1 := hmoeb m D (by omega) hD1
  have h2 := hlandau m hm
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
