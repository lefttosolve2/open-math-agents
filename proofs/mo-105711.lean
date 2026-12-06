import OMAStatements.S_mo_105711

-- Problem: mo-105711
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  have key : ∀ (G : Matrix (Fin n) (Fin n) K → K),
      ((∀ d : Fin n → K, G (Matrix.diagonal d) = ∏ i, d i) ∧
        ∀ (t : Matrix.TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
          G (t.toMatrix * A) = G A ∧ G (A * t.toMatrix) = G A) →
      ∀ (L L' : List (Matrix.TransvectionStruct (Fin n) K)) (D : Fin n → K),
        G ((L.map Matrix.TransvectionStruct.toMatrix).prod * Matrix.diagonal D *
          (L'.map Matrix.TransvectionStruct.toMatrix).prod) = ∏ i, D i := by
    rintro G ⟨hd, ht⟩
    have hl : ∀ (L : List (Matrix.TransvectionStruct (Fin n) K)) (A : Matrix (Fin n) (Fin n) K),
        G ((L.map Matrix.TransvectionStruct.toMatrix).prod * A) = G A := by
      intro L
      induction L with
      | nil => intro A; simp
      | cons t L ih => intro A; rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, (ht t _).1, ih]
    have hr : ∀ (L : List (Matrix.TransvectionStruct (Fin n) K)) (A : Matrix (Fin n) (Fin n) K),
        G (A * (L.map Matrix.TransvectionStruct.toMatrix).prod) = G A := by
      intro L
      induction L with
      | nil => intro A; simp
      | cons t L ih => intro A; rw [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, ih, (ht t _).2]
    intro L L' D
    rw [hr, hl, hd]
  have hdet : (∀ d : Fin n → K, Matrix.det (Matrix.diagonal d) = ∏ i, d i) ∧
        ∀ (t : Matrix.TransvectionStruct (Fin n) K) (A : Matrix (Fin n) (Fin n) K),
          Matrix.det (t.toMatrix * A) = Matrix.det A ∧ Matrix.det (A * t.toMatrix) = Matrix.det A :=
    ⟨fun d => Matrix.det_diagonal, fun t A =>
      ⟨by rw [Matrix.det_mul, t.det, one_mul], by rw [Matrix.det_mul, t.det, mul_one]⟩⟩
  refine ⟨Matrix.det, hdet, ?_⟩
  intro F hF
  funext M
  obtain ⟨L, L', D, h⟩ := Matrix.Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  rw [h, key F hF, key Matrix.det hdet]
