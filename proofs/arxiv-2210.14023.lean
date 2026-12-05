import OMAStatements.S_arxiv_2210_14023
import Mathlib

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

theorem OMA.solution : type_of% @OMA.S_arxiv_2210_14023.main := by
  intro ι _ _ A B hA hB
  dsimp only [OMA.S_arxiv_2210_14023.geometricMean]
  have hPu : IsUnit (CFC.sqrt A) :=
    CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hA.isStrictlyPositive
  have hQu : IsUnit (CFC.sqrt B) :=
    CFC.isUnit_sqrt_iff_isStrictlyPositive.mpr hB.isStrictlyPositive
  have hB0 : (0 : Matrix ι ι ℂ) ≤ B := hB.isStrictlyPositive.nonneg
  have hPs : star (CFC.sqrt A) = CFC.sqrt A :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg A)).star_eq
  have hQs : star (CFC.sqrt B) = CFC.sqrt B :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg B)).star_eq
  have hQQ : CFC.sqrt B * CFC.sqrt B = B := CFC.sqrt_mul_sqrt_self B hB0
  generalize CFC.sqrt A = P at *
  generalize CFC.sqrt B = Q at *
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hPu
  have hQdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQu
  have hPiP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPdet
  have hQQi : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQdet
  have hQiQ : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q hQdet
  have hPis : star (P⁻¹) = P⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hPs]
  have hQis : star (Q⁻¹) = Q⁻¹ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_nonsing_inv,
      ← Matrix.star_eq_conjTranspose, hQs]
  have hN0 : (0 : Matrix ι ι ℂ) ≤ P⁻¹ * B * P⁻¹ := by
    have := star_left_conjugate_nonneg hB0 (P⁻¹)
    rwa [hPis] at this
  have hMM := CFC.sqrt_mul_sqrt_self (P⁻¹ * B * P⁻¹) hN0
  have hMs : star (CFC.sqrt (P⁻¹ * B * P⁻¹)) = CFC.sqrt (P⁻¹ * B * P⁻¹) :=
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  generalize CFC.sqrt (P⁻¹ * B * P⁻¹) = M at *
  have hNW : (P⁻¹ * B * P⁻¹) * (P * Q⁻¹ * Q⁻¹ * P) = 1 := by
    rw [← hQQ]
    calc P⁻¹ * (Q * Q) * P⁻¹ * (P * Q⁻¹ * Q⁻¹ * P)
        = P⁻¹ * Q * (Q * (P⁻¹ * P) * Q⁻¹) * Q⁻¹ * P := by simp only [mul_assoc]
      _ = 1 := by rw [hPiP, mul_one, hQQi, mul_one, mul_assoc P⁻¹, hQQi, mul_one, hPiP]
  have h1 : M * (M * (P * Q⁻¹ * Q⁻¹ * P)) = 1 := by rw [← mul_assoc, hMM, hNW]
  have h2 : (M * (P * Q⁻¹ * Q⁻¹ * P)) * M = 1 := mul_eq_one_comm.mp h1
  refine ⟨M * P * Q⁻¹, Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
  · rw [star_mul, star_mul, hQis, hPs, hMs, ← h2]
    simp only [mul_assoc]
  · simp only [mul_assoc, hQiQ, mul_one]
