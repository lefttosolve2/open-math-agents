import OMAStatements.S_mo_230836
import Mathlib

lemma OMA.map_mul_D {R : Type} [CommRing R] (D : Derivation ℤ R R) {n : ℕ}
    (a b : Matrix (Fin n) (Fin n) R) :
    (a * b).map D = a.map D * b + a * b.map D := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
    Derivation.leibniz, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem OMA.solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  have h1 : ((1 : Matrix (Fin n) (Fin n) R)).map D = 0 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  refine ⟨?_, ?_⟩
  · simp [OMA.S_mo_230836.act, h1]
  · intro g h
    have hh : (h : Matrix (Fin n) (Fin n) R) *
        ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 := Units.mul_inv h
    have key : ∀ y : Matrix (Fin n) (Fin n) R, (h : Matrix (Fin n) (Fin n) R) *
        (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) * y) = y := by
      intro y
      rw [← Matrix.mul_assoc, hh, Matrix.one_mul]
    simp only [OMA.S_mo_230836.act, Units.val_mul, mul_inv_rev, OMA.map_mul_D]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, key]
    abel
