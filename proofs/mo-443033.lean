import OMAStatements.S_mo_443033
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
A two-dimensional counterexample to the proposed sufficient condition in
MathOverflow443033. Set J=[[0,-1],[1,0]], B=(π/2)J and α=log₂3. Then
B+Bᵀ=0. At the times0,1,2 the upper kernel blocks are J,-J,J.
The vectors (1,0),(0,1),(-1,-1) give quadratic sum−2.

The source answer by Bazin uses rotations for a pointwise matrix-exponential
question. The source author and Iosif Pinelis distinguish that question from
kernel positivity in the comments. Here the actual source kernel and its
finite quadratic sum are evaluated using the genuine matrix exponential.

Source: https://mathoverflow.net/questions/443033/positive-definiteness-of-a-matrix-valued-function
-/

open scoped Matrix.Norms.Operator

namespace OMA.S_mo_443033

private def rotation : ℂ →+* Matrix (Fin 2) (Fin 2) ℝ where
  toFun z := !![z.re, -z.im; z.im, z.re]
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Complex.mul_re, Complex.mul_im] <;> ring
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' z w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    ring

private lemma rotation_continuous : Continuous rotation := by
  change Continuous (fun z : ℂ => !![z.re, -z.im; z.im, z.re])
  fun_prop

private def J : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]

private noncomputable def B : Matrix (Fin 2) (Fin 2) ℝ := (Real.pi / 2) • J

private noncomputable def exponent : ℝ := Real.logb 2 3

private lemma exponent_pos : 0 < exponent :=
  Real.logb_pos (by norm_num) (by norm_num)

private lemma exponent_lt_two : exponent < 2 := by
  apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 3)).2
  norm_num

private lemma two_rpow_exponent : (2 : ℝ) ^ exponent = 3 :=
  Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)

private lemma rotation_imaginary : rotation ((Real.pi : ℂ) / 2 * Complex.I) = B := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, B, J, Complex.mul_re, Complex.mul_im]

private lemma exp_B : NormedSpace.exp B = J := by
  have h := NormedSpace.map_exp rotation rotation_continuous
    ((Real.pi : ℂ) / 2 * Complex.I)
  rw [← Complex.exp_eq_exp_ℂ, Complex.exp_pi_div_two_mul_I, rotation_imaginary] at h
  convert h.symm using 1 <;> rfl

private lemma B_transpose : B.transpose = -B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [B, J]

private lemma B_sym_part : (B + B.transpose).PosSemidef := by
  rw [B_transpose, add_neg_cancel]
  exact Matrix.PosSemidef.zero

private lemma exp_three_B : NormedSpace.exp ((3 : ℝ) • B) = -J := by
  have he : (3 : ℝ) • B = (3 : ℕ) • B := by
    ext i j
    norm_num [smul_eq_mul, Matrix.smul_apply]
  rw [he, Matrix.exp_nsmul, exp_B]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [J, pow_succ, Matrix.mul_apply, Fin.sum_univ_succ]

private lemma exp_neg_B : NormedSpace.exp (-B) = J.transpose := by
  rw [← B_transpose, Matrix.exp_transpose, exp_B]

private lemma exp_neg_three_B : NormedSpace.exp (-((3 : ℝ) • B)) = (-J).transpose := by
  have he : -((3 : ℝ) • B) = ((3 : ℝ) • B).transpose := by
    rw [Matrix.transpose_smul, B_transpose, smul_neg]
  rw [he, Matrix.exp_transpose, exp_three_B]

private def times : Fin 3 → ℝ := ![0, 1, 2]

private def vectors : Fin 3 → Fin 2 → ℝ := ![![1, 0], ![0, 1], ![-1, -1]]

private def blocks : Fin 3 → Fin 3 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![![1, J, -J], ![J.transpose, 1, J], ![(-J).transpose, J.transpose, 1]]

private lemma kernel_values (i j : Fin 3) : kernel B exponent (times i) (times j) = blocks i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [kernel, times, blocks, two_rpow_exponent, B_transpose,
      exp_B, exp_three_B, exp_neg_B, exp_neg_three_B]

private lemma negative_sum :
    (∑ i, ∑ j, dotProduct (vectors i)
      ((kernel B exponent (times i) (times j)).mulVec (vectors j))) = -2 := by
  simp_rw [kernel_values]
  norm_num [vectors, blocks, J, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]


end OMA.S_mo_443033

open OMA.S_mo_443033

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443033.main) := by
  intro h
  have hn := h 2 (by decide) B exponent exponent_pos exponent_lt_two B_sym_part 3 times vectors
  rw [negative_sum] at hn
  norm_num at hn
