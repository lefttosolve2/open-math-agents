import OMAStatements.S_mo_482170
import Mathlib.Tactic.Ring

open PowerSeries
open OMA.S_mo_482170

namespace RationalBasisProof
noncomputable section

def F (k : ℕ) : PowerSeries ℚ := mk (row k)

private lemma row_link (k : ℕ) :
    (1 + C ((k+1 : ℕ) : ℚ) * X) * F k =
    (1 - C ((k+1 : ℕ) : ℚ) * X) * (C (row k 0) + X * F (k+1)) := by
  let t := ((k+1 : ℕ) : ℚ)
  change (1 + C t * X) * F k = (1 - C t * X) * (C (row k 0) + X * F (k+1))
  rw [add_mul, one_mul, sub_mul, one_mul, mul_assoc, mul_assoc]
  ext n
  cases n with
  | zero => simp [F, coeff_zero_eq_constantCoeff_apply, t]
  | succ n =>
    simp only [map_add, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_C,
      Nat.succ_ne_zero, if_false, zero_add]
    cases n with
    | zero =>
      simp [F, coeff_zero_eq_constantCoeff_apply, row, carry, t]
      <;> ring
    | succ n =>
      simp only [map_add, coeff_C, Nat.succ_ne_zero, if_false, zero_add, coeff_succ_X_mul,
        F, coeff_mk, row, carry, t]
      ring

private lemma weighted (k : ℕ) :
    F k = weight (k+1) * (C (row k 0) + X * F (k+1)) := by
  let d : PowerSeries ℚ := 1 + C ((k+1 : ℕ) : ℚ) * X
  have hd : constantCoeff d ≠ 0 := by simp [d]
  calc
    F k = d⁻¹ * (d * F k) := by rw [← mul_assoc, PowerSeries.inv_mul_cancel d hd, one_mul]
    _ = _ := by rw [show d * F k = _ from row_link k]; unfold weight; ring

private lemma telescopes (n : ℕ) :
    1 + X * F 0 = (∑ k ∈ Finset.range (n+1), C (a k) * (X : PowerSeries ℚ)^k * basis k)
      + X^(n+1) * (basis n * F n) := by
  induction n with
  | zero => simp [a, basis]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have hb : basis (n+1) = basis n * weight (n+1) := Finset.prod_range_succ _ _
    rw [weighted n, hb]
    rw [show a (n+1) = row n 0 from rfl, pow_succ (X : PowerSeries ℚ) (n+1)]
    ring

end
end RationalBasisProof

theorem OMA.solution : type_of% @OMA.S_mo_482170.main := by
  intro n
  have H := congrArg (coeff (R := ℚ) n) (RationalBasisProof.telescopes n)
  simp only [map_add, coeff_X_pow_mul', Nat.not_succ_le_self, if_false, add_zero] at H
  rw [← H]
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [coeff_succ_X_mul, RationalBasisProof.F, coeff_mk, row, coeff_one]

