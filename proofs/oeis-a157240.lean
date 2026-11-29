import OMAStatements.S_oeis_a157240
import Mathlib

/-!
Complete disproof of Creighton Dement's conjecture in OEIS A157240.

Under the Wedderburn isomorphism H tensor_R H ~= M_4(R) given by (a tensor b)(z) = a z conj(b),
4 * tes(x) is the matrix trace Tr(M(x)) and sigma(x) corresponds to C M(x) C where
C = diag(1, -1, -1, -1). Taking the rank-1 idempotent M = v w^T with v = (1, 1, 0, 0) and
w = (3/4, 1/4, 0, 0) gives an explicit dyadic-rational floretion x0 satisfying:
  * x0^2 = x0, so 4 * tes(x0^0) = 4 and 4 * tes(x0^n) = 1 for all n >= 1 (hence integralScalarPowers x0);
  * x0 + sigma(x0) = (1/2)(1 tensor 1) + (1/2)(i tensor i) + (1/4)(j tensor j) + (1/4)(k tensor k);
  * 4 * tes((x0 + sigma(x0))^2) = 5 / 2, which is not an integer.
-/

namespace OMA.A157240Disproof

open scoped Quaternion TensorProduct
open OMA.S_oeis_a157240

private def e0 : Hamilton := ⟨1, 0, 0, 0⟩
private def e1 : Hamilton := ⟨0, 1, 0, 0⟩
private def e2 : Hamilton := ⟨0, 0, 1, 0⟩
private def e3 : Hamilton := ⟨0, 0, 0, 1⟩

private noncomputable def q0 : Hamilton := ⟨1 / 4, -(1 / 8), 0, 0⟩
private noncomputable def q1 : Hamilton := ⟨1 / 8, 1 / 4, 0, 0⟩
private noncomputable def q2 : Hamilton := ⟨0, 0, 1 / 8, -(1 / 4)⟩
private noncomputable def q3 : Hamilton := ⟨0, 0, 1 / 4, 1 / 8⟩

private noncomputable def x0 : Floretion :=
  e0 ⊗ₜ[ℝ] q0 + e1 ⊗ₜ[ℝ] q1 + e2 ⊗ₜ[ℝ] q2 + e3 ⊗ₜ[ℝ] q3

private noncomputable def y0 : Floretion :=
  (1 / 2 : ℝ) • (e0 ⊗ₜ[ℝ] e0) + (1 / 2 : ℝ) • (e1 ⊗ₜ[ℝ] e1) +
  (1 / 4 : ℝ) • (e2 ⊗ₜ[ℝ] e2) + (1 / 4 : ℝ) • (e3 ⊗ₜ[ℝ] e3)

private lemma e0_eq_one : e0 = (1 : Hamilton) := by
  ext <;> simp [e0]

private lemma q0_decomp : q0 = (1 / 4 : ℝ) • e0 + (-(1 / 8) : ℝ) • e1 := by
  ext <;> simp [q0, e0, e1]

private lemma q1_decomp : q1 = (1 / 8 : ℝ) • e0 + (1 / 4 : ℝ) • e1 := by
  ext <;> simp [q1, e0, e1]

private lemma q2_decomp : q2 = (1 / 8 : ℝ) • e2 + (-(1 / 4) : ℝ) • e3 := by
  ext <;> simp [q2, e2, e3]

private lemma q3_decomp : q3 = (1 / 4 : ℝ) • e2 + (1 / 8 : ℝ) • e3 := by
  ext <;> simp [q3, e2, e3]

private lemma e0_mul_e0 : e0 * e0 = e0 := by ext <;> simp [e0]
private lemma e1_mul_e1 : e1 * e1 = -e0 := by ext <;> simp [e0, e1]
private lemma e2_mul_e2 : e2 * e2 = -e0 := by ext <;> simp [e0, e2]
private lemma e3_mul_e3 : e3 * e3 = -e0 := by ext <;> simp [e0, e3]

private lemma e0_mul_e1 : e0 * e1 = e1 := by ext <;> simp [e0, e1]
private lemma e1_mul_e0 : e1 * e0 = e1 := by ext <;> simp [e0, e1]
private lemma e2_mul_e3 : e2 * e3 = e1 := by ext <;> simp [e1, e2, e3]
private lemma e3_mul_e2 : e3 * e2 = -e1 := by ext <;> simp [e1, e2, e3]

private lemma e0_mul_e2 : e0 * e2 = e2 := by ext <;> simp [e0, e2]
private lemma e2_mul_e0 : e2 * e0 = e2 := by ext <;> simp [e0, e2]
private lemma e3_mul_e1 : e3 * e1 = e2 := by ext <;> simp [e1, e2, e3]
private lemma e1_mul_e3 : e1 * e3 = -e2 := by ext <;> simp [e1, e2, e3]

private lemma e0_mul_e3 : e0 * e3 = e3 := by ext <;> simp [e0, e3]
private lemma e3_mul_e0 : e3 * e0 = e3 := by ext <;> simp [e0, e3]
private lemma e1_mul_e2 : e1 * e2 = e3 := by ext <;> simp [e1, e2, e3]
private lemma e2_mul_e1 : e2 * e1 = -e3 := by ext <;> simp [e1, e2, e3]

private lemma idemp_0 : q0 * q0 - q1 * q1 - q2 * q2 - q3 * q3 = q0 := by
  ext <;> simp [q0, q1, q2, q3] <;> norm_num

private lemma idemp_1 : q0 * q1 + q1 * q0 + q2 * q3 - q3 * q2 = q1 := by
  ext <;> simp [q0, q1, q2, q3] <;> norm_num

private lemma idemp_2 : q0 * q2 + q2 * q0 + q3 * q1 - q1 * q3 = q2 := by
  ext <;> simp [q0, q1, q2, q3] <;> norm_num

private lemma idemp_3 : q0 * q3 + q3 * q0 + q1 * q2 - q2 * q1 = q3 := by
  ext <;> simp [q0, q1, q2, q3] <;> norm_num

private lemma x0_mul_x0 : x0 * x0 = x0 := by
  unfold x0
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    e0_mul_e0, e1_mul_e1, e2_mul_e2, e3_mul_e3,
    e0_mul_e1, e1_mul_e0, e2_mul_e3, e3_mul_e2,
    e0_mul_e2, e2_mul_e0, e3_mul_e1, e1_mul_e3,
    e0_mul_e3, e3_mul_e0, e1_mul_e2, e2_mul_e1,
    TensorProduct.neg_tmul]
  have h0 : e0 ⊗ₜ[ℝ] (q0 * q0) + -(e0 ⊗ₜ[ℝ] (q1 * q1)) + -(e0 ⊗ₜ[ℝ] (q2 * q2)) + -(e0 ⊗ₜ[ℝ] (q3 * q3)) =
      e0 ⊗ₜ[ℝ] q0 := by
    conv_rhs => rw [← idemp_0]
    simp only [TensorProduct.tmul_sub]
    abel
  have h1 : e1 ⊗ₜ[ℝ] (q0 * q1) + e1 ⊗ₜ[ℝ] (q1 * q0) + e1 ⊗ₜ[ℝ] (q2 * q3) + -(e1 ⊗ₜ[ℝ] (q3 * q2)) =
      e1 ⊗ₜ[ℝ] q1 := by
    conv_rhs => rw [← idemp_1]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub]
    abel
  have h2 : e2 ⊗ₜ[ℝ] (q0 * q2) + e2 ⊗ₜ[ℝ] (q2 * q0) + e2 ⊗ₜ[ℝ] (q3 * q1) + -(e2 ⊗ₜ[ℝ] (q1 * q3)) =
      e2 ⊗ₜ[ℝ] q2 := by
    conv_rhs => rw [← idemp_2]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub]
    abel
  have h3 : e3 ⊗ₜ[ℝ] (q0 * q3) + e3 ⊗ₜ[ℝ] (q3 * q0) + e3 ⊗ₜ[ℝ] (q1 * q2) + -(e3 ⊗ₜ[ℝ] (q2 * q1)) =
      e3 ⊗ₜ[ℝ] q3 := by
    conv_rhs => rw [← idemp_3]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub]
    abel
  rw [← h0, ← h1, ← h2, ← h3]
  abel

private lemma x0_pow_succ (n : ℕ) : x0 ^ (n + 1) = x0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, x0_mul_x0]

private lemma repr_zero (a : Hamilton) : quaternionBasis.repr a 0 = a.re := by
  have h : a = a.re • quaternionBasis 0 + a.imI • quaternionBasis 1 +
      a.imJ • quaternionBasis 2 + a.imK • quaternionBasis 3 := by
    ext <;> simp [quaternionBasis, QuaternionAlgebra.basisOneIJK]
  conv_lhs => rw [h]
  simp [map_add, map_smul, Module.Basis.repr_self]

private lemma tes_tmul (a b : Hamilton) : tes (a ⊗ₜ[ℝ] b) = a.re * b.re := by
  change ((quaternionBasis.tensorProduct quaternionBasis).repr (a ⊗ₜ[ℝ] b)) (0, 0) = a.re * b.re
  rw [Module.Basis.tensorProduct_repr_tmul_apply, repr_zero, repr_zero, smul_eq_mul, mul_comm]

private lemma tes_one : tes (1 : Floretion) = 1 := by
  have h1 : (1 : Floretion) = e0 ⊗ₜ[ℝ] e0 := by
    rw [e0_eq_one, Algebra.TensorProduct.one_def]
  rw [h1, tes_tmul]
  simp [e0]

private lemma tes_x0 : tes x0 = 1 / 4 := by
  unfold x0
  simp only [map_add, tes_tmul, e0, e1, e2, e3, q0, q1, q2, q3]
  norm_num

private lemma x0_integral : integralScalarPowers x0 := by
  intro n
  cases n with
  | zero =>
    refine ⟨4, ?_⟩
    rw [pow_zero, tes_one]
    norm_num
  | succ k =>
    refine ⟨1, ?_⟩
    rw [x0_pow_succ, tes_x0]
    norm_num

private lemma sigma_tmul (a b : Hamilton) : sigma (a ⊗ₜ[ℝ] b) = b ⊗ₜ[ℝ] a := by
  simp [sigma]

private lemma x0_add_sigma : x0 + sigma x0 = y0 := by
  have hs : sigma x0 = q0 ⊗ₜ[ℝ] e0 + q1 ⊗ₜ[ℝ] e1 + q2 ⊗ₜ[ℝ] e2 + q3 ⊗ₜ[ℝ] e3 := by
    unfold x0
    rw [map_add, map_add, map_add, sigma_tmul, sigma_tmul, sigma_tmul, sigma_tmul]
  rw [hs]
  unfold x0 y0
  simp only [q0_decomp, q1_decomp, q2_decomp, q3_decomp,
    TensorProduct.tmul_add, TensorProduct.add_tmul, TensorProduct.tmul_smul, TensorProduct.smul_tmul]
  module

private lemma tes_y0_sq : tes (y0 ^ 2) = 5 / 8 := by
  rw [sq]
  unfold y0
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    Algebra.TensorProduct.tmul_mul_tmul, map_add, map_smul, tes_tmul, e0, e1, e2, e3]
  norm_num

end OMA.A157240Disproof

open OMA.S_oeis_a157240 OMA.A157240Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a157240.main) := by
  intro hmain
  have hy : integralScalarPowers (x0 + sigma x0) := hmain x0 x0_integral
  obtain ⟨z, hz⟩ := hy 2
  rw [x0_add_sigma, tes_y0_sq] at hz
  have h2z : ((2 * z : ℤ) : ℝ) = (5 : ℝ) := by
    push_cast
    linarith
  have h2z_int : (2 * z : ℤ) = 5 := by exact_mod_cast h2z
  omega
