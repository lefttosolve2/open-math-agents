import OMAStatements.S_mo_158437
import Mathlib

namespace OMA.D158437

open Matrix

theorem key_main :
    ∀ (K U V W : Type) [Field K] [Fintype U] [DecidableEq U] [Fintype V]
      [Fintype W] [DecidableEq W]
      (A : Matrix U U K) (B : Matrix U V K) (C : Matrix U W K)
      (D : Matrix V U K) (E : Matrix V V K) (F : Matrix V W K)
      (G : Matrix W U K) (H : Matrix W V K) (I : Matrix W W K),
      IsUnit A.det → IsUnit (I - G * A⁻¹ * C).det →
      IsUnit (fromBlocks A C G I).det ∧
      (E - D * A⁻¹ * B) -
          (F - D * A⁻¹ * C) * (I - G * A⁻¹ * C)⁻¹ * (H - G * A⁻¹ * B) =
        E - fromCols D F * (fromBlocks A C G I)⁻¹ * fromRows B H := by
  intro K U V W _ _ _ _ _ _ A B C D E F G H I hA hS
  set S := I - G * A⁻¹ * C with hSdef
  have hI : I = S + G * A⁻¹ * C := by rw [hSdef]; abel
  have hAc : ∀ {X : Type} [Fintype X] (Y : Matrix U X K), A * (A⁻¹ * Y) = Y :=
    fun Y => Matrix.mul_nonsing_inv_cancel_left A Y hA
  have hSc : ∀ {X : Type} [Fintype X] (Y : Matrix W X K), S * (S⁻¹ * Y) = Y :=
    fun Y => Matrix.mul_nonsing_inv_cancel_left S Y hS
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hA
  have hSS : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS
  set N : Matrix (U ⊕ W) (U ⊕ W) K :=
    fromBlocks (A⁻¹ + A⁻¹ * C * S⁻¹ * G * A⁻¹) (-(A⁻¹ * C * S⁻¹)) (-(S⁻¹ * G * A⁻¹)) S⁻¹ with hN
  have hMN : fromBlocks A C G I * N = 1 := by
    rw [hN, fromBlocks_multiply, ← fromBlocks_one]
    congr 1
    · simp only [Matrix.mul_add, Matrix.mul_neg, Matrix.mul_assoc, hAc, hAA]
      abel
    · simp only [Matrix.mul_neg, Matrix.mul_assoc, hAc]
      abel
    · rw [hI]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc,
        hSc]
      abel
    · rw [hI]
      simp only [Matrix.mul_neg, Matrix.add_mul, Matrix.mul_assoc, hSS]
      abel
  have hinv : (fromBlocks A C G I)⁻¹ = N := Matrix.inv_eq_right_inv hMN
  refine ⟨Matrix.isUnit_det_of_right_inverse hMN, ?_⟩
  rw [hinv, hN, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg,
    Matrix.neg_mul, Matrix.mul_assoc]
  abel

end OMA.D158437

theorem OMA.solution : type_of% @OMA.S_mo_158437.main := OMA.D158437.key_main
