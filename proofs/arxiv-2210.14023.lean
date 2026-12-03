import OMAStatements.S_arxiv_2210_14023
import Mathlib

open OMA.S_arxiv_2210_14023
open scoped ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main := by
  intro ι _ _ A B hA hB
  set P : Matrix ι ι ℂ := CFC.sqrt A
  set Q : Matrix ι ι ℂ := CFC.sqrt B
  have hP_sq : P * P = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hQ_sq : Q * Q = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hP_star : star P = P := (CFC.sqrt_nonneg A).star_eq
  have hQ_star : star Q = Q := (CFC.sqrt_nonneg B).star_eq
  have hP_unit : IsUnit P.det := by
    have hdet : P.det * P.det = A.det := by rw [← Matrix.det_mul, hP_sq]
    have hA_ne : A.det ≠ 0 := hA.det_pos.ne'
    have hP_ne : P.det ≠ 0 := fun h0 => hA_ne (by rw [← hdet, h0, zero_mul])
    exact isUnit_iff_ne_zero.mpr hP_ne
  have hQ_unit : IsUnit Q.det := by
    have hdet : Q.det * Q.det = B.det := by rw [← Matrix.det_mul, hQ_sq]
    have hB_ne : B.det ≠ 0 := hB.det_pos.ne'
    have hQ_ne : Q.det ≠ 0 := fun h0 => hB_ne (by rw [← hdet, h0, zero_mul])
    exact isUnit_iff_ne_zero.mpr hQ_ne
  have hPPi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_unit
  have hPiP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_unit
  have hQQi : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ_unit
  have hQiQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQ_unit
  have hPi_star : star P⁻¹ = P⁻¹ := by
    change (P⁻¹)ᴴ = P⁻¹
    rw [Matrix.conjTranspose_nonsing_inv]
    change (star P)⁻¹ = P⁻¹
    rw [hP_star]
  have hQi_star : star Q⁻¹ = Q⁻¹ := by
    change (Q⁻¹)ᴴ = Q⁻¹
    rw [Matrix.conjTranspose_nonsing_inv]
    change (star Q)⁻¹ = Q⁻¹
    rw [hQ_star]
  have hM_psd : (P⁻¹ * B * P⁻¹).PosSemidef := by
    have h1 : P⁻¹ * B * P⁻¹ = P⁻¹ᴴ * B * P⁻¹ := by
      change P⁻¹ * B * P⁻¹ = star P⁻¹ * B * P⁻¹
      rw [hPi_star]
    rw [h1]
    exact hB.posSemidef.conjTranspose_mul_mul_same P⁻¹
  set R : Matrix ι ι ℂ := CFC.sqrt (P⁻¹ * B * P⁻¹)
  have hR_sq : R * R = P⁻¹ * B * P⁻¹ := CFC.sqrt_mul_sqrt_self _ hM_psd.nonneg
  have hR_star : star R = R := (CFC.sqrt_nonneg _).star_eq
  refine ⟨R * P * Q⁻¹, ?_, ?_⟩
  · have hleft : star (R * P * Q⁻¹) * (R * P * Q⁻¹) = 1 := by
      rw [star_mul, star_mul, hQi_star, hP_star, hR_star]
      calc Q⁻¹ * (P * R) * (R * P * Q⁻¹)
          = Q⁻¹ * P * (R * R) * P * Q⁻¹ := by simp [Matrix.mul_assoc]
        _ = Q⁻¹ * P * (P⁻¹ * B * P⁻¹) * P * Q⁻¹ := by rw [hR_sq]
        _ = Q⁻¹ * (P * P⁻¹) * B * (P⁻¹ * P) * Q⁻¹ := by simp [Matrix.mul_assoc]
        _ = Q⁻¹ * B * Q⁻¹ := by rw [hPPi, hPiP, Matrix.mul_one, Matrix.mul_one]
        _ = Q⁻¹ * (Q * Q) * Q⁻¹ := by rw [hQ_sq]
        _ = (Q⁻¹ * Q) * (Q * Q⁻¹) := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hQiQ, hQQi, Matrix.mul_one]
    have hright : (R * P * Q⁻¹) * star (R * P * Q⁻¹) = 1 :=
      mul_eq_one_comm.mp hleft
    exact ⟨hleft, hright⟩
  · unfold geometricMean
    change P * R * P = P * (R * P * Q⁻¹) * Q
    calc P * R * P = P * R * P * 1 := by rw [Matrix.mul_one]
      _ = P * R * P * (Q⁻¹ * Q) := by rw [hQiQ]
      _ = P * (R * P * Q⁻¹) * Q := by simp [Matrix.mul_assoc]
