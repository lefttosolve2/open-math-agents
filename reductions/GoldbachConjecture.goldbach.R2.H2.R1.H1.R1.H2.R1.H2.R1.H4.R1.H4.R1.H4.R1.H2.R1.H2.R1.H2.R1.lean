import OMAReductions.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib

/-!
# Twin-Prime Product Upper Shield & Pure Selberg–Landau Lower Bound (`m > 500,000`)

Reduces `GoldbachConjecture.goldbach...H4.R1.H2.R1.H2.R1.H2` (`m > 500,000`) to:
* `H1`: Uniform upper bound `2 * ∏_{p ∈ (primesLE D).erase 2} (1 - 1/(p - 1)²) ≤ 27 / 20` for all `D ≥ 23`.
* `H2`: Pure positive Selberg–Landau inner-sum lower bound `11 / 10 ≤ ∑_{p ≤ D, p ∤ m} (log p / (p - 1)) * inner(p)`
  for all `m > 500,000` (since `27 / 20 - 11 / 10 = 1 / 4`).
-/

namespace OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

open Finset
open scoped BigOperators

/-- Twin-prime Euler-product upper shield for `D ≥ 23`. -/
def H1 : Prop :=
  ∀ D : ℕ, 23 ≤ D →
    2 * (∏ p ∈ (Nat.primesLE D).erase 2, (1 - 1 / (((p : ℝ) - 1) ^ 2))) ≤ 27 / 20

/-- Positive Selberg–Landau prime-weighted totient sum lower bound for `m > 500,000`. -/
def H2 : Prop :=
  ∀ m : ℕ, 500000 < m →
    11 / 10 ≤
      ∑ p ∈ ((Nat.primesLE (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))))).erase 2).filter
          (fun p => ¬ p ∣ m),
        (Real.log (p : ℝ) / ((p : ℝ) - 1)) *
          (∑ e ∈ (Finset.Icc 1 (Nat.sqrt ((2 * m) / Nat.sqrt (Nat.sqrt (2 * m))) / p)).filter
              (fun e => Odd e ∧ Nat.Coprime e (p * m)),
            (ArithmeticFunction.moebius e : ℝ) / (Nat.totient e : ℝ))

theorem main : H1 → H2 →
    OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro hTwin hLandau m hm
  let r : ℕ := Nat.sqrt (Nat.sqrt (2 * m))
  let D : ℕ := Nat.sqrt ((2 * m) / r)
  have hr31 : 31 ≤ r := by
    dsimp [r]
    exact Nat.le_sqrt.mpr (Nat.le_sqrt.mpr (by omega))
  have hr4 : r ^ 4 ≤ 2 * m := by
    have hr2 : r ^ 2 ≤ Nat.sqrt (2 * m) := by simpa [pow_two] using Nat.sqrt_le (Nat.sqrt (2 * m))
    have hs2 : (Nat.sqrt (2 * m)) ^ 2 ≤ 2 * m := by simpa [pow_two] using Nat.sqrt_le (2 * m)
    calc
      r ^ 4 = (r ^ 2) ^ 2 := by ring
      _ ≤ (Nat.sqrt (2 * m)) ^ 2 := Nat.pow_le_pow_left hr2 2
      _ ≤ 2 * m := hs2
  have hD23 : 23 ≤ D := by
    dsimp [D]
    refine Nat.le_sqrt.mpr ((Nat.le_div_iff_mul_le (by omega : 0 < r)).mpr ?_)
    have hr3 : 529 ≤ r ^ 3 := by
      have : 31 ^ 3 ≤ r ^ 3 := Nat.pow_le_pow_left hr31 3
      omega
    calc
      23 * 23 * r = 529 * r := by ring
      _ ≤ r ^ 3 * r := Nat.mul_le_mul_right r hr3
      _ = r ^ 4 := by ring
      _ ≤ 2 * m := hr4
  have h1 := hTwin D hD23
  have h2 := hLandau m hm
  dsimp [D, r] at h1
  linarith

end OMA.R_GoldbachConjecture_goldbach_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1
