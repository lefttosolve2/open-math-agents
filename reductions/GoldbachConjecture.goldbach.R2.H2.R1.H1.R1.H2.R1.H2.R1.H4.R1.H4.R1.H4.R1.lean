import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1
import Mathlib

/-!
# Infinite Singular-Series Euler-Product Decomposition for Binary Goldbach (`500,000 < m`)

Reduces `GoldbachConjecture.goldbach.R2.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H4.R1.H4` to:
* `H1`: Unconditional infinite Euler-product lower bound `5 / 4 < S_euler D m` for all `m ≥ 1, D ≥ 13`,
* `H2`: Landau–Euler divisor-sum truncation bound `S_euler D m - (odd_sum D - even_sum D) ≤ 1 / 4`
  at the Bombieri–Vinogradov scale `D = Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))`.
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1

open Finset
open scoped BigOperators

private lemma cutoff_ge_179 {m : ℕ} (hm : 500000 < m) :
    179 ≤ Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) := by
  set N := 2 * m
  have hN : 1000002 ≤ N := by omega
  set s := Nat.sqrt N
  set r := Nat.sqrt s
  have hs_ge : 1000 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hr_ge : 31 ≤ r := Nat.le_sqrt.mpr (by omega)
  have hr2_le_s : r * r ≤ s := Nat.sqrt_le s
  have hs2_le_N : s * s ≤ N := Nat.sqrt_le N
  have hr4_le_N : (r * r) * (r * r) ≤ N := (Nat.mul_le_mul hr2_le_s hr2_le_s).trans hs2_le_N
  suffices hdiv : 179 * 179 ≤ N / r from Nat.le_sqrt.mpr hdiv
  by_cases hr31 : r = 31
  · rw [hr31]
    omega
  · have hr32 : 32 ≤ r := by omega
    have hr3_ge : 179 * 179 ≤ r * (r * r) := by
      calc 179 * 179 ≤ 32 * (32 * 32) := by decide
        _ ≤ r * (r * r) := Nat.mul_le_mul hr32 (Nat.mul_le_mul hr32 hr32)
    have hmul_le : (r * (r * r)) * r ≤ N := by
      calc (r * (r * r)) * r = (r * r) * (r * r) := by ring
        _ ≤ N := hr4_le_N
    exact hr3_ge.trans ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr hmul_le)

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ D : ℕ, 13 ≤ D →
    (5 / 4 : ℝ) < 2 * (∏ p ∈ (Nat.primesLE D).erase 2, (1 - 1 / (((p : ℝ) - 1) ^ 2))) ∧
    2 * (∏ p ∈ (Nat.primesLE D).erase 2, (1 - 1 / (((p : ℝ) - 1) ^ 2))) ≤
      2 * (∏ p ∈ (Nat.primesLE D).erase 2, (1 - 1 / (((p : ℝ) - 1) ^ 2))) *
        (∏ p ∈ ((Nat.primesLE D).erase 2).filter (fun p => p ∣ m),
          ((p : ℝ) - 1) / ((p : ℝ) - 2))

def H2 : Prop :=
  ∀ m : ℕ, 500000 < m →
    2 * (∏ p ∈ (Nat.primesLE (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).erase 2,
          (1 - 1 / (((p : ℝ) - 1) ^ 2))) -
      ((∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
          (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 1)),
        Real.log (d : ℝ) / (Nat.totient d : ℝ)) -
       (∑ d ∈ ((Finset.Icc 2 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).filter
          (fun d => Nat.Coprime d (2 * m) ∧ Squarefree d ∧ ArithmeticFunction.cardFactors d % 2 = 0)),
        Real.log (d : ℝ) / (Nat.totient d : ℝ))) ≤ 1 / 4

theorem main : H1 → H2 → OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro heuler htrunc m hm
  have hD179 := cutoff_ge_179 hm
  obtain ⟨h1, _hmod⟩ := heuler m (by omega) (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m)))) (by omega)
  have h2 := htrunc m hm
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1
