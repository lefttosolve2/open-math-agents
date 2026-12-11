import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib

/-!
# Landau Prime-Factorization Formula for the Truncated Goldbach Singular Series (`500,000 < m`)

Reduces `GoldbachConjecture.goldbach...H4.R1.H2.R1.H2` (`500,000 < m`) to:
* `H1`: Exact unconditional Landau double-sum factorization for all `m, D ≥ 1`:
  `- ∑_{1 ≤ d ≤ D, Odd d, gcd(d, m)=1} μ(d) (log d / φ(d)) =
     ∑_{p ∈ ((primesLE D).erase 2).filter (¬ · ∣ m)} (log p / (p - 1)) *
       ∑_{1 ≤ e ≤ D / p, Odd e, gcd(e, p * m)=1} μ(e) / φ(e)`,
* `H2`: Selberg–Landau inner-sum bound
  `2 * twinProd D - ∑_{p} (log p / (p - 1)) * ∑_{e ≤ D / p} μ(e) / φ(e) ≤ 1 / 4`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ (m D : ℕ), 1 ≤ m → 1 ≤ D →
    - (∑ d ∈ (Finset.Icc 1 D).filter (fun d => Odd d ∧ Nat.Coprime d m),
        (ArithmeticFunction.moebius d : ℝ) * (Real.log (d : ℝ) / (Nat.totient d : ℝ))) =
    ∑ p ∈ ((Nat.primesLE D).erase 2).filter (fun p => ¬ p ∣ m),
      (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
        (∑ e ∈ (Finset.Icc 1 (D / p)).filter (fun e => Odd e ∧ Nat.Coprime e (p * m)),
          (ArithmeticFunction.moebius e : ℝ) / (Nat.totient e : ℝ))

def H2 : Prop :=
  ∀ m : ℕ, 500000 < m →
    2 * (∏ p ∈ (Nat.primesLE (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).erase 2,
          (1 - 1 / (((p : ℝ) - 1) ^ 2))) -
      (∑ p ∈ ((Nat.primesLE (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).erase 2).filter
          (fun p => ¬ p ∣ m),
        (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
          (∑ e ∈ (Finset.Icc 1 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) / p)).filter
              (fun e => Odd e ∧ Nat.Coprime e (p * m)),
            (ArithmeticFunction.moebius e : ℝ) / (Nat.totient e : ℝ))) ≤ 1 / 4

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro hlandau hsel m hm
  set D := Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))
  have hD1 : 1 ≤ D := by
    have hr_pos : 0 < Nat.sqrt (Nat.sqrt (2 * m)) := Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega))
    have hr_le : Nat.sqrt (Nat.sqrt (2 * m)) ≤ 2 * m :=
      (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
    exact Nat.le_sqrt.mpr (by rw [one_mul]; exact (Nat.le_div_iff_mul_le hr_pos).mpr (by omega))
  have h1 := hlandau m D (by omega) hD1
  have h2 := hsel m hm
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
