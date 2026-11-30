import OMAStatements.S_mo_230836
import Mathlib

-- Entrywise derivation satisfies Leibniz for matrix products: `(AB)' = A'B + AB'`, and `1' = 0`.

namespace OMA.P230836

theorem leib {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) : (A * B).map D = A.map D * B + A * B.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
    smul_eq_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem one_map {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ} :
    (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
  ext i j
  simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
  split_ifs <;> simp

end OMA.P230836

open OMA.P230836 OMA.S_mo_230836 in
theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  refine ⟨?_, fun g h => ?_⟩
  · simp [act, one_map]
  · have hh : ∀ Y : Matrix (Fin n) (Fin n) R,
        (h : Matrix (Fin n) (Fin n) R) * (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * Y) = Y := by
      intro Y; rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
    simp only [act, mul_inv_rev, Units.val_mul, leib, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, hh]
    abel
