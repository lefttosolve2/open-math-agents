import OMAStatements.S_mo_360988
import Mathlib

-- Over ℚ, B⁻¹ = (det B)⁻¹ • adj B and the adjugate commutes with the cast, so
-- A B⁻¹ = (det B)⁻¹ • (A adj B); it is integral iff det B divides every entry of A adj B.

namespace OMA.P360988

open OMA.S_mo_360988 Matrix

theorem key {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) :
    overRat A * (overRat B)⁻¹ = ((B.det : ℚ))⁻¹ • overRat (A * B.adjugate) := by
  rw [Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Ring.inverse_eq_inv',
    show overRat (A * B.adjugate) = overRat A * overRat B.adjugate from map_mul _ _ _,
    Matrix.mul_smul]
  rfl

end OMA.P360988

open OMA.S_mo_360988 OMA.P360988 in
theorem OMA.solution : type_of% @OMA.S_mo_360988.main := by
  intro n A B _ hB
  have hd : ((B.det : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hB
  have e : (B.map fun x => (x : ℚ)).det = (B.det : ℚ) := by
    have := (RingHom.map_det (Int.castRingHom ℚ) B).symm
    simpa using this
  constructor
  · rintro ⟨C, hC⟩ i j
    have h := congrFun (congrFun hC i) j
    rw [key] at h
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
      eq_intCast] at h
    refine ⟨C i j, ?_⟩
    have h2 : (((A * B.adjugate) i j : ℤ) : ℚ) = ((B.det * C i j : ℤ) : ℚ) := by
      push_cast
      rw [h]
      field_simp
      try rw [e]
    exact_mod_cast h2
  · intro h
    choose C hC using h
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    rw [key]
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply,
      eq_intCast, Matrix.of_apply, hC]
    push_cast
    field_simp
    try rw [e, mul_div_assoc, div_self hd, mul_one]
