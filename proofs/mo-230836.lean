import OMAStatements.S_mo_230836
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  have hL : ∀ A B : Matrix (Fin n) (Fin n) R, (A * B).map D = A.map D * B + A * B.map D := by
    intro A B; ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, Derivation.leibniz,
      smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro k _ <;> ring
  constructor
  · simp only [OMA.S_mo_230836.act, inv_one, Units.val_one, one_mul, mul_one]
    have : (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
      ext i j; simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]; split_ifs <;> simp
    rw [this, add_zero]
  · intro g h
    simp only [OMA.S_mo_230836.act, mul_inv_rev, Units.val_mul, hL]
    have hh : (h : Matrix (Fin n) (Fin n) R) * ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 :=
      Units.mul_inv h
    have e : (g : Matrix (Fin n) (Fin n) R).map D * (h : Matrix (Fin n) (Fin n) R) *
        (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R)) =
        (g : Matrix (Fin n) (Fin n) R).map D * ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (h : Matrix (Fin n) (Fin n) R), hh, Matrix.one_mul]
    rw [Matrix.add_mul, e]
    noncomm_ring
