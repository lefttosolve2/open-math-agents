import OMAStatements.S_mo_379949
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_379949.main := by
  intro m n r _ _ _ _ _ _ B C hB hC
  let Bp : Matrix r m ℂ :=
    (conjTranspose B * B)⁻¹ * conjTranspose B
  let Cp : Matrix n r ℂ :=
    conjTranspose C * (C * conjTranspose C)⁻¹
  have hBp : Bp * B = 1 := by
    dsimp [Bp]
    rw [Matrix.mul_assoc, nonsing_inv_mul _ hB]
  have hCp : C * Cp = 1 := by
    dsimp [Cp]
    rw [← Matrix.mul_assoc, mul_nonsing_inv _ hC]
  have hMinvH : conjTranspose ((conjTranspose B * B)⁻¹) =
      (conjTranspose B * B)⁻¹ := by
    have h := conjTranspose_nonsing_inv (conjTranspose B * B)
    first
      | simpa [conjTranspose_mul] using h
      | simpa [conjTranspose_mul] using h.symm
  have hNinvH : conjTranspose ((C * conjTranspose C)⁻¹) =
      (C * conjTranspose C)⁻¹ := by
    have h := conjTranspose_nonsing_inv (C * conjTranspose C)
    first
      | simpa [conjTranspose_mul] using h
      | simpa [conjTranspose_mul] using h.symm
  have hAX : (B * C) * (Cp * Bp) = B * Bp := by
    calc
      (B * C) * (Cp * Bp) = B * (C * Cp) * Bp := by
        simp only [Matrix.mul_assoc]
      _ = B * Bp := by
        rw [hCp]
        simp
  have hXA : (Cp * Bp) * (B * C) = Cp * C := by
    calc
      (Cp * Bp) * (B * C) = Cp * (Bp * B) * C := by
        simp only [Matrix.mul_assoc]
      _ = Cp * C := by
        rw [hBp]
        simp
  have hBpH : conjTranspose (B * Bp) = B * Bp := by
    dsimp [Bp]
    rw [conjTranspose_mul]
    simp [conjTranspose_mul, hMinvH, Matrix.mul_assoc]
  have hCpH : conjTranspose (Cp * C) = Cp * C := by
    dsimp [Cp]
    rw [conjTranspose_mul]
    simp [conjTranspose_mul, hNinvH, Matrix.mul_assoc]
  have hdecomp :
      conjTranspose C * (C * conjTranspose C)⁻¹ *
        (conjTranspose B * B)⁻¹ * conjTranspose B = Cp * Bp := by
    simp only [Cp, Bp, Matrix.mul_assoc]
  unfold OMA.S_mo_379949.IsMoorePenrose
  rw [hdecomp]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      (B * C) * (Cp * Bp) * (B * C) =
          B * (C * Cp) * (Bp * B) * C := by
        simp only [Matrix.mul_assoc]
      _ = B * C := by
        rw [hCp, hBp]
        simp
  · calc
      (Cp * Bp) * (B * C) * (Cp * Bp) =
          Cp * (Bp * B) * (C * Cp) * Bp := by
        simp only [Matrix.mul_assoc]
      _ = Cp * Bp := by
        rw [hBp, hCp]
        simp
  · rw [hAX]
    exact hBpH
  · rw [hXA]
    exact hCpH
