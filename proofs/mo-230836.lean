import OMAStatements.S_mo_230836
import Mathlib

namespace OMA.P_mo_230836

theorem map_mul_D {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) :
    (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem map_one_D {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [Matrix.one_apply_ne h]

end OMA.P_mo_230836

open OMA.S_mo_230836 OMA.P_mo_230836 in
theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  constructor
  · simp [act, map_one_D]
  · intro g h
    simp only [act, Matrix.GeneralLinearGroup.coe_mul, mul_inv_rev, map_mul_D]
    have hh : (h : Matrix (Fin n) (Fin n) R) * ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := by
      rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have hh2 : (h : Matrix (Fin n) (Fin n) R) * (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) = ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
      rw [← Matrix.mul_assoc, hh, Matrix.one_mul]
    rw [hh2]
    abel
