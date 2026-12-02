import OMAStatements.S_mo_360988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360988.main := by
  intro n A B hA hB
  have hBq : (B.det : ℚ) ≠ 0 := by exact_mod_cast hB
  have hdet : (OMA.S_mo_360988.overRat B).det = (B.det : ℚ) := by
    unfold OMA.S_mo_360988.overRat
    rw [← RingHom.map_det]; simp
  have hinv : (OMA.S_mo_360988.overRat B)⁻¹
      = (B.det : ℚ)⁻¹ • OMA.S_mo_360988.overRat B.adjugate := by
    rw [Matrix.inv_def, hdet, Ring.inverse_eq_inv']
    unfold OMA.S_mo_360988.overRat
    rw [← RingHom.map_adjugate]
  have key : ∀ i j, (OMA.S_mo_360988.overRat A * (OMA.S_mo_360988.overRat B)⁻¹) i j
      = ((A * B.adjugate) i j : ℚ) / B.det := by
    intro i j
    rw [hinv, Matrix.mul_smul, Matrix.smul_apply]
    have : (OMA.S_mo_360988.overRat A * OMA.S_mo_360988.overRat B.adjugate)
        = OMA.S_mo_360988.overRat (A * B.adjugate) := by
      unfold OMA.S_mo_360988.overRat
      rw [map_mul]
    rw [this]
    simp [OMA.S_mo_360988.overRat, div_eq_inv_mul]
  constructor
  · rintro ⟨C, hC⟩ i j
    have h := congrFun (congrFun hC i) j
    rw [key] at h
    simp only [OMA.S_mo_360988.overRat, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom] at h
    refine ⟨C i j, ?_⟩
    have : ((A * B.adjugate) i j : ℚ) = (B.det : ℚ) * (C i j : ℚ) := by
      rw [h]; field_simp
    exact_mod_cast this
  · intro h
    refine ⟨Matrix.of fun i j => (A * B.adjugate) i j / B.det, ?_⟩
    ext i j
    rw [key]
    simp only [OMA.S_mo_360988.overRat, RingHom.mapMatrix_apply, Matrix.map_apply,
      Int.coe_castRingHom, Matrix.of_apply]
    rw [Int.cast_div (h i j) hBq]
