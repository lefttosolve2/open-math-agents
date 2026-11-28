import OMAStatements.S_mo_508592
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

import Mathlib.FieldTheory.Separable

/-!
A four-dimensional counterexample to MathOverflow508592.
Take A=diag(J₂(1),J₂(2)) and B exchanging the two two-dimensional blocks.
The commutator has square −I, excluding simultaneous triangularization.
Every commuting C has two upper triangular Toeplitz diagonal blocks, and
χ_(CB)(X)=(X²−xz)². Thus CB cannot have four distinct eigenvalues.

The source author Jacques already suggested this centralizer shape. A prior
source comment by vengy links an AI counterexample, and a public research
audit reports independently verifying such a counterexample. The linked
paste text was inaccessible during this formalization. We make no claim
that the counterexample is new mathematics. The argument below verifies
explicit matrices and all hypotheses directly in Lean.

Source: https://mathoverflow.net/questions/508592/product-of-a-matrix-with-the-centralizer-of-another-one
Prior counterexample link: https://pastebin.com/raw/6WBWjsHn
Prior audit: https://github.com/con123-gif/URT-Enhanced-v2.0/blob/0d9f6158eab82b785c0ec57d56458f00fc2d6ff1/research_archive/2026-11-27_left_to_solve/FRESH_TARGET_SOURCE_GATES_AFTER_A401895.md
-/

namespace OMA.S_mo_508592

private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ

private def A : Mat := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 2, 1; 0, 0, 0, 2]
private noncomputable def Ainv : Mat := !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1/2, -1/4; 0, 0, 0, 1/2]
private def B : Mat := !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0]

private lemma AAinv : A * Ainv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Ainv, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma AinvA : Ainv * A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, Ainv, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma BB : B * B = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private noncomputable def Au : Matˣ := ⟨A, Ainv, AAinv, AinvA⟩
private def Bu : Matˣ := ⟨B, B, BB, BB⟩

private lemma commutator_sq : (A * B - B * A) * (A * B - B * A) = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, B, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

private lemma upper_commutator_column (U V : Mat) (hU : U.IsUpperTriangular)
    (hV : V.IsUpperTriangular) (i : Fin 4) : (U * V - V * U) i 0 = 0 := by
  have hu10 : U 1 0 = 0 := hU (by decide)
  have hu20 : U 2 0 = 0 := hU (by decide)
  have hu30 : U 3 0 = 0 := hU (by decide)
  have hv10 : V 1 0 = 0 := hV (by decide)
  have hv20 : V 2 0 = 0 := hV (by decide)
  have hv30 : V 3 0 = 0 := hV (by decide)
  fin_cases i <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, hu10, hu20, hu30, hv10, hv20, hv30,
      mul_comm] <;> ring

private lemma conj_mul (P : Matˣ) (M N : Mat) :
    ((P : Mat) * M * ↑(P⁻¹)) * ((P : Mat) * N * ↑(P⁻¹)) =
      (P : Mat) * (M * N) * ↑(P⁻¹) := by
  simp [mul_assoc]

private lemma not_simultaneous : ¬ ∃ P : Matˣ,
    ((P : Mat) * A * ↑(P⁻¹)).IsUpperTriangular ∧
    ((P : Mat) * B * ↑(P⁻¹)).IsUpperTriangular := by
  rintro ⟨P, hU, hV⟩
  let U : Mat := (P : Mat) * A * ↑(P⁻¹)
  let V : Mat := (P : Mat) * B * ↑(P⁻¹)
  have hD : U * V - V * U = (P : Mat) * (A * B - B * A) * ↑(P⁻¹) := by
    dsimp [U, V]
    rw [conj_mul, conj_mul, mul_sub, sub_mul]
  have hs : (U * V - V * U) * (U * V - V * U) = -1 := by
    rw [hD, conj_mul, commutator_sq]
    simp
  have hz (i : Fin 4) : (U * V - V * U) i 0 = 0 :=
    upper_commutator_column U V hU hV i
  have he := congrArg (fun M : Mat => M 0 0) hs
  norm_num [Matrix.mul_apply, hz] at he

private def central (x y z w : ℂ) : Mat :=
  !![x, y, 0, 0; 0, x, 0, 0; 0, 0, z, w; 0, 0, 0, z]

private lemma centralizer_shape (C : Mat) (h : C * A = A * C) :
    C = central (C 0 0) (C 0 1) (C 2 2) (C 2 3) := by
  have h00 := congrArg (fun M : Mat => M 0 0) h
  have h01 := congrArg (fun M : Mat => M 0 1) h
  have h02 := congrArg (fun M : Mat => M 0 2) h
  have h03 := congrArg (fun M : Mat => M 0 3) h
  have h12 := congrArg (fun M : Mat => M 1 2) h
  have h13 := congrArg (fun M : Mat => M 1 3) h
  have h20 := congrArg (fun M : Mat => M 2 0) h
  have h21 := congrArg (fun M : Mat => M 2 1) h
  have h22 := congrArg (fun M : Mat => M 2 2) h
  have h23 := congrArg (fun M : Mat => M 2 3) h
  have h30 := congrArg (fun M : Mat => M 3 0) h
  have h31 := congrArg (fun M : Mat => M 3 1) h
  have hsuc : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  norm_num [A, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three, hsuc] at h00 h01 h02 h03 h12 h13 h20 h21 h22 h23 h30 h31
  have c10 : C 1 0 = 0 := h00
  have c11 : C 1 1 = C 0 0 := by linear_combination -h01
  have c12 : C 1 2 = 0 := by linear_combination h12
  have c02 : C 0 2 = 0 := by linear_combination h02 + h12
  have c13 : C 1 3 = 0 := by linear_combination h13 - h12
  have c03 : C 0 3 = 0 := by linear_combination h03 - h02 - 2 * h12 + h13
  have c30 : C 3 0 = 0 := by linear_combination -h30
  have c20 : C 2 0 = 0 := by linear_combination -h20 + h30
  have c31 : C 3 1 = 0 := by linear_combination -h31 - h30
  have c21 : C 2 1 = 0 := by linear_combination -h21 - h20 + h31 + 2 * h30
  have c32 : C 3 2 = 0 := by linear_combination -h22
  have c33 : C 3 3 = C 2 2 := by linear_combination -h23
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [central, c10, c11, c12, c02, c13, c03, c30, c20, c31, c21, c32, c33]

private def reorder : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim ![0, 2] ![1, 3]
  invFun := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
  left_inv := by decide
  right_inv := by decide

private lemma central_B_charpoly (x y z w : ℂ) :
    (central x y z w * B).charpoly = (Polynomial.X ^ 2 - Polynomial.C (x * z)) ^ 2 := by
  let D : Matrix (Fin 2) (Fin 2) ℂ := !![0, x; z, 0]
  let E : Matrix (Fin 2) (Fin 2) ℂ := !![0, y; w, 0]
  have hr : Matrix.reindex reorder.symm reorder.symm (central x y z w * B) =
      Matrix.fromBlocks D E 0 D := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.reindex_apply, reorder, Matrix.fromBlocks, D, E, central, B,
        Matrix.mul_apply, Fin.sum_univ_succ, Matrix.cons_val_two, Matrix.cons_val_three]
  rw [← Matrix.charpoly_reindex reorder.symm, hr, Matrix.charpoly_fromBlocks_zero₂₁]
  have hd : D.charpoly = Polynomial.X ^ 2 - Polynomial.C (x * z) := by
    norm_num [D, Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two,
      Matrix.diagonal_apply, Matrix.map_apply]
    ring
  simp only [hd, pow_two]


open Polynomial

private lemma not_distinct_diagonalizable
    (M : Matrix (Fin 4) (Fin 4) ℂ) (z : ℂ)
    (hchar : M.charpoly = (X ^ 2 - C z) ^ 2) :
    ¬ ∃ (P : (Matrix (Fin 4) (Fin 4) ℂ)ˣ) (d : Fin 4 → ℂ),
      Function.Injective d ∧
        (P : Matrix (Fin 4) (Fin 4) ℂ) * M *
          (↑(P⁻¹) : Matrix (Fin 4) (Fin 4) ℂ) = Matrix.diagonal d := by
  rintro ⟨P, d, hd, hP⟩
  have hsep : (Matrix.diagonal d).charpoly.Separable := by
    rw [Matrix.charpoly_diagonal]
    exact separable_prod_X_sub_C_iff.mpr hd
  have hconj : (Matrix.diagonal d).charpoly = M.charpoly := by
    rw [← hP]
    simpa only [Matrix.coe_units_inv] using Matrix.charpoly_units_conj P M
  rw [hconj, hchar] at hsep
  have hunit : ¬ IsUnit (X ^ 2 - C z) := by
    apply Polynomial.not_isUnit_of_natDegree_pos
    simp only [Polynomial.natDegree_X_pow_sub_C]
    decide
  have htwo := (hsep.of_pow hunit (by decide)).2
  exact (by decide : (2 : ℕ) ≠ 1) htwo

private lemma counterexample : ¬ (type_of% @OMA.S_mo_508592.main) := by
  intro h
  obtain ⟨C, hC, hD⟩ := h 4 (by decide) Au Bu not_simultaneous
  have hs := centralizer_shape C.val hC.eq
  have hc : (C.val * B).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (C.val 0 0 * C.val 2 2)) ^ 2 := by
    conv_lhs => rw [hs]
    exact central_B_charpoly _ _ _ _
  exact not_distinct_diagonalizable (C.val * B) _ hc hD

end OMA.S_mo_508592

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_508592.main) :=
  OMA.S_mo_508592.counterexample
