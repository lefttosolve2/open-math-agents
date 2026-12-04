import OMAStatements.S_mo_105711

namespace OMA.P_mo_105711

open OMA.S_mo_105711 Matrix

theorem solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  classical
  refine ⟨Matrix.det, ⟨fun d => Matrix.det_diagonal, fun t A => ?_⟩, fun F ⟨hdiag, hinv⟩ => ?_⟩
  · have htdet : t.toMatrix.det = 1 := by
      rcases t with ⟨i, j, hij, c⟩
      rw [TransvectionStruct.toMatrix_mk]
      exact Matrix.det_transvection_of_ne (i := i) (j := j) hij c
    exact ⟨by rw [det_mul, htdet, one_mul], by rw [det_mul, htdet, mul_one]⟩
  · ext A
    obtain ⟨L, L', D, hA⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec A
    have hleft : ∀ (M : List (TransvectionStruct (Fin n) K)) (B : Matrix (Fin n) (Fin n) K),
        F ((M.map TransvectionStruct.toMatrix).prod * B) = F B := by
      intro M
      induction M with
      | nil => intro B; simp
      | cons t M ih =>
        intro B
        simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc]
        rw [(hinv t _).1, ih]
    have hright : ∀ (M : List (TransvectionStruct (Fin n) K)) (B : Matrix (Fin n) (Fin n) K),
        F (B * (M.map TransvectionStruct.toMatrix).prod) = F B := by
      intro M
      induction M with
      | nil => intro B; simp
      | cons t M ih =>
        intro B
        simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc]
        rw [ih, (hinv t _).2]
    rw [hA, Matrix.mul_assoc, hleft L, hright L', hdiag D]
    simp only [det_mul, TransvectionStruct.det_toMatrix_prod, one_mul, mul_one, det_diagonal]

end OMA.P_mo_105711

theorem OMA.solution : type_of% @OMA.S_mo_105711.main :=
  OMA.P_mo_105711.solution
