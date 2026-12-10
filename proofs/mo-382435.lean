import OMAStatements.S_mo_382435
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open scoped BigOperators
open Finset Polynomial

namespace OMA.S_mo_382435

private noncomputable def q0 (j : ℕ) : ℝ[X] :=
  ∑ k ∈ range j, monomial (k + 1)
    ((k.factorial : ℝ) * (j.stirlingSecond (k + 1) : ℝ))

private theorem q1 (j k : ℕ) :
    (q0 j).coeff (k + 1) =
      (k.factorial : ℝ) * (j.stirlingSecond (k + 1) : ℝ) := by
  classical
  rw [q0, finsetSum_coeff]
  by_cases hk : k < j
  · rw [Finset.sum_eq_single_of_mem k (mem_range.mpr hk)]
    · simp
    · intro i _ hi
      apply coeff_monomial_of_ne
      exact fun h => hi (Nat.add_right_cancel h.symm)
  · rw [Nat.stirlingSecond_eq_zero_of_lt (by omega : j < k + 1)]
    simp only [Nat.cast_zero, mul_zero]
    apply Finset.sum_eq_zero
    intro i hi
    apply coeff_monomial_of_ne
    intro h
    have := mem_range.mp hi
    omega

private noncomputable def q2 : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  (LinearMap.mulLeft ℝ (X * (1 + X))).comp derivative

private theorem q3 (p : ℝ[X]) :
    q2 p = X * (1 + X) * p.derivative := rfl

private theorem q4 (j : ℕ) :
    q2 (q0 (j + 1)) = q0 (j + 2) := by
  apply Polynomial.ext
  intro k
  rw [q3]
  cases k with
  | zero => simp only [mul_assoc, coeff_X_mul_zero, q0, finsetSum_coeff,
      coeff_monomial_succ, sum_const_zero]
  | succ k =>
    rw [show X * (1 + X) * (q0 (j + 1)).derivative =
        X * (q0 (j + 1)).derivative +
          X * (X * (q0 (j + 1)).derivative) by ring,
      coeff_add, coeff_X_mul, coeff_X_mul, coeff_derivative,
      q1, q1, Nat.stirlingSecond_succ_succ (j + 1) k]
    cases k with
    | zero => simp [Nat.stirlingSecond_succ_zero, add_comm]
    | succ k =>
      rw [coeff_X_mul, coeff_derivative, q1, Nat.factorial_succ]
      push_cast
      ring

private noncomputable def q5 (j : ℕ) : ℝ[X] :=
  ((-2 : ℝ) ^ (j + 1) / ((j + 1).factorial : ℝ)) • q0 (j + 1)

private theorem q6 (j : ℕ) :
    (-2 : ℝ) • q2 (q5 j) =
      ((j : ℝ) + 2) • q5 (j + 1) := by
  simp only [q5, LinearMap.map_smul, q4, smul_smul]
  congr 1
  rw [Nat.factorial_succ (j + 1), pow_succ (-2 : ℝ) (j + 1)]
  push_cast
  field_simp [Nat.factorial_ne_zero]
  ring

private noncomputable def q7 (b : ℕ → ℝ[X]) (n : ℕ) : ℝ[X] :=
  ∑ j ∈ range (n + 1), (n.choose j : ℝ) • b j

private theorem q8 (b : ℕ → ℝ[X]) (n : ℕ) :
    q7 b (n + 1) =
      q7 b n + q7 (fun j => b (j + 1)) n := by
  have hz : (n.choose (n + 1) : ℝ) • b (n + 1) = 0 := by
    simp
  have hbase :
      (∑ j ∈ range (n + 1), (n.choose (j + 1) : ℝ) • b (j + 1)) + b 0 =
        q7 b n := by
    calc
      _ = ∑ j ∈ range (n + 2), (n.choose j : ℝ) • b j := by
        rw [sum_range_succ' (fun j => (n.choose j : ℝ) • b j) (n + 1),
          Nat.choose_zero_right, Nat.cast_one, one_smul]
      _ = _ := by rw [sum_range_succ, hz, add_zero, q7]
  calc
    q7 b (n + 1) =
        (∑ j ∈ range (n + 1), (n.choose (j + 1) : ℝ) • b (j + 1)) +
          b 0 + q7 (fun j => b (j + 1)) n := by
      unfold q7
      rw [sum_range_succ']
      simp only [Nat.choose_zero_right, Nat.cast_one, one_smul, Nat.choose_succ_succ,
        Nat.cast_add, add_smul, sum_add_distrib]
      abel
    _ = _ := by rw [hbase]

private theorem q9 (b : ℕ → ℝ[X]) (n : ℕ) :
    q7 (fun j => ((j : ℝ) + 2) • b j) (n + 1) =
      ((n : ℝ) + 3) • q7 b (n + 1) -
        ((n : ℝ) + 1) • q7 b n := by
  have hz : (n.choose (n + 1) : ℝ) • b (n + 1) = 0 := by
    simp
  unfold q7
  rw [show (∑ j ∈ range (n + 1), (n.choose j : ℝ) • b j) =
      ∑ j ∈ range (n + 2), (n.choose j : ℝ) • b j by
        rw [sum_range_succ (fun j => (n.choose j : ℝ) • b j) (n + 1), hz, add_zero]]
  rw [smul_sum, smul_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hle : j ≤ n + 1 := by have := mem_range.mp hj; omega
  have hchoose :
      (n.choose j : ℝ) * ((n : ℝ) + 1) =
        ((n + 1).choose j : ℝ) * ((n : ℝ) + 1 - (j : ℝ)) := by
    exact_mod_cast (Nat.choose_mul_succ_eq n j)
  simp only [smul_smul, ← sub_smul]
  congr 1
  linear_combination hchoose

private theorem qa (n : ℕ) :
    (-2 : ℝ) • q2 (q7 q5 n) =
      q7 (fun j => ((j : ℝ) + 2) • q5 (j + 1)) n := by
  unfold q7
  rw [map_sum, smul_sum]
  apply sum_congr rfl
  intro j _
  rw [LinearMap.map_smul, smul_comm, q6]

private theorem qb (n : ℕ) :
    ((n : ℝ) + 3) • q7 q5 (n + 2) =
      (2 * ((n : ℝ) + 2)) • q7 q5 (n + 1) -
        ((n : ℝ) + 1) • q7 q5 n +
        (-2 : ℝ) • q2 (q7 q5 (n + 1)) := by
  rw [qa,
    q9 (fun j => q5 (j + 1))]
  have hnext := q8 q5 (n + 1)
  have hprev := q8 q5 n
  rw [eq_sub_of_add_eq' hnext.symm, eq_sub_of_add_eq' hprev.symm]
  module

private theorem qc :
    coefficientPolynomial 1 = q7 q5 0 := by
  simp [coefficientPolynomial, q7, q5, q0,
    ← C_mul_X_pow_eq_monomial, Nat.stirlingSecond_self, smul_eq_C_mul, map_ofNat]

private theorem qd (p : ℝ[X]) :
    (2 : ℝ[X]) * X * (1 + X) * p.derivative = (2 : ℝ) • q2 p := by
  simp only [q3, smul_eq_C_mul, map_ofNat, mul_assoc]

private theorem qe :
    coefficientPolynomial 2 = q7 q5 1 := by
  have hd := q6 0
  rw [show q5 0 = coefficientPolynomial 1 by
    simpa [q7] using qc.symm] at hd
  simp only [Nat.cast_zero, zero_add] at hd
  have hs :
      q7 (fun j => q5 (j + 1)) 0 = q5 1 := by
    simp [q7]
  rw [q8, hs, ← qc]
  calc
    coefficientPolynomial 2 =
        (2 : ℝ)⁻¹ • ((2 : ℝ) • coefficientPolynomial 1 -
          (2 : ℝ) • q2 (coefficientPolynomial 1)) := by
      rw [coefficientPolynomial.eq_3 0]
      simp only [Nat.cast_zero, zero_add, mul_one, zero_smul, sub_zero, qd]
    _ = _ := by
      rw [sub_eq_add_neg, ← neg_smul, hd]
      module

private theorem qf (n : ℕ) :
    coefficientPolynomial (n + 1) = q7 q5 n := by
  induction n using Nat.twoStepInduction with
  | zero => exact qc
  | one => exact qe
  | more n hprev hnext =>
    rw [show n + 2 + 1 = (n + 1) + 2 by omega, coefficientPolynomial, hnext, hprev,
      Nat.cast_add, Nat.cast_one, qd, sub_eq_add_neg, ← neg_smul]
    have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    have h3 : (n : ℝ) + 1 + 2 = (n : ℝ) + 3 := by ring
    have hn : (n : ℝ) + 3 ≠ 0 := by positivity
    rw [h2, h3, ← qb, smul_smul, inv_mul_cancel₀ hn, one_smul]

end OMA.S_mo_382435

open OMA.S_mo_382435 in
theorem OMA.solution : type_of% @OMA.S_mo_382435.main := by
  intro n
  rw [coefficient, qf]
  congr 1
  unfold q7 q5 q0
  simp only [eval_finsetSum, eval_smul, eval_monomial]
  apply sum_congr rfl
  intro j _
  rw [mul_assoc]
  congr 2
  apply sum_congr rfl
  intro k _
  rw [div_eq_mul_inv, inv_pow]
