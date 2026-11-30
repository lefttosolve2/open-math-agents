import OMAStatements.S_mo_273641
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

-- With c = xy - yx: tr c = 0, so c² is scalar (Cayley-Hamilton), hence tr x · x + tr y · y is
-- scalar. Polarized Cayley-Hamilton gives xc + cx = tr x · c, and
-- tr x · c = (tr x · x) y - y (tr x · x) = (s - tr y · y) y - y (s - tr y · y) = 0.

namespace OMA.P273641

open Matrix

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

theorem CH (A : M) : A * A = trace A • A - det A • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two, det_fin_two] <;> ring

theorem pol (A B : M) :
    A * B + B * A = trace A • B + trace B • A + (trace (A * B) - trace A * trace B) • (1 : M) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, trace_fin_two] <;> ring

theorem anti (x y : M) (h : x ^ 2 + y ^ 2 = 1 + (x * y - y * x) ^ 2) :
    x * (x * y - y * x) + (x * y - y * x) * x = 0 := by
  set c := x * y - y * x with hc
  have trc : trace c = 0 := by
    rw [hc]; simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have trxc : trace (x * c) = 0 := by
    rw [hc]; simp [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hcc : c * c = -det c • (1 : M) := by
    rw [CH c, trc, zero_smul, zero_sub, neg_smul]
  have e1 : x * c + c * x = trace x • c := by
    rw [pol, trc, trxc]; simp
  have h' : x * x = 1 + c * c - y * y := by
    rw [sq, sq, sq] at h
    exact eq_sub_of_add_eq h
  have e2 : trace x • x = (1 + det x + det y - det c) • (1 : M) - trace y • y := by
    have hx := CH x
    have hy := CH y
    rw [h', hcc] at hx
    have : trace x • x = 1 + -det c • (1 : M) - y * y + det x • (1 : M) := by
      rw [hx]; abel
    rw [this, hy]
    module
  have e3 : trace x • c = (trace x • x) * y - y * (trace x • x) := by
    rw [hc, smul_sub, smul_mul_assoc, mul_smul_comm]
  rw [e1, e3, e2]
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  abel

end OMA.P273641

open OMA.P273641 in
theorem OMA.solution : type_of% @OMA.S_mo_273641.main := by
  intro x y _ _ h
  have hy : y ^ 2 + x ^ 2 = 1 + (y * x - x * y) ^ 2 := by
    rw [add_comm, h, show y * x - x * y = -(x * y - y * x) by abel, neg_sq]
  have ax := anti x y h
  have ay := anti y x hy
  rw [show y * x - x * y = -(x * y - y * x) by abel, mul_neg, neg_mul, ← neg_add,
    neg_eq_zero] at ay
  constructor
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ax, smul_zero]
  · rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ay, smul_zero]
