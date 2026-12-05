import OMAStatements.S_mo_230836

namespace OMA.P_mo_230836

open OMA.S_mo_230836

theorem solution : type_of% @OMA.S_mo_230836.main := by
  intro R _ D n x
  have hmap_one : (1 : Matrix (Fin n) (Fin n) R).map D = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hmap_mul : ∀ A B : Matrix (Fin n) (Fin n) R,
      (A * B).map D = A.map D * B + A * B.map D := by
    intro A B
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum,
      Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun k _ => mul_comm _ _
  constructor
  · unfold act
    simp [hmap_one]
  · intro g h
    unfold act
    have hmul_val : ((g * h : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
        (g : Matrix (Fin n) (Fin n) R) * (h : Matrix (Fin n) (Fin n) R) := rfl
    have hinv_val : (((g * h)⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) =
        ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
        ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
      rw [mul_inv_rev]; rfl
    have hhh : (h : Matrix (Fin n) (Fin n) R) * ((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) = 1 :=
      Units.mul_inv h
    rw [hmul_val, hinv_val, hmap_mul]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    have hterm : (g : Matrix (Fin n) (Fin n) R).map D *
        ((h : Matrix (Fin n) (Fin n) R) *
          (((h⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) *
            ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R))) =
        (g : Matrix (Fin n) (Fin n) R).map D *
          ((g⁻¹ : GL (Fin n) R) : Matrix (Fin n) (Fin n) R) := by
      rw [← Matrix.mul_assoc (h : Matrix (Fin n) (Fin n) R), hhh, Matrix.one_mul]
    rw [hterm]
    abel

end OMA.P_mo_230836

theorem OMA.solution : type_of% @OMA.S_mo_230836.main :=
  OMA.P_mo_230836.solution
