import OMAStatements.S_mo_105711

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  refine ⟨Matrix.det, ⟨fun d => det_diagonal, fun t A => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [det_mul, TransvectionStruct.det, one_mul]
  · rw [det_mul, TransvectionStruct.det, mul_one]
  · rintro G ⟨hdiag, hinv⟩
    have hleft : ∀ (Ls : List (TransvectionStruct (Fin n) K)) (X : Matrix (Fin n) (Fin n) K),
        G ((Ls.map TransvectionStruct.toMatrix).prod * X) = G X := by
      intro Ls
      induction Ls with
      | nil => intro X; simp
      | cons t Ls ih =>
        intro X
        rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, (hinv t _).1, ih]
    have hright : ∀ (Ls : List (TransvectionStruct (Fin n) K)) (X : Matrix (Fin n) (Fin n) K),
        G (X * (Ls.map TransvectionStruct.toMatrix).prod) = G X := by
      intro Ls
      induction Ls with
      | nil => intro X; simp
      | cons t Ls ih =>
        intro X
        rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, ih, (hinv t _).2]
    funext M
    obtain ⟨Ls, Ls', D, hM⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
    rw [hM, hright, hleft, hdiag, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod,
      det_diagonal, one_mul, mul_one]
