import OMAStatements.S_mo_105711

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_105711.main := by
  intro K _ n
  refine ⟨Matrix.det, ⟨fun _ => Matrix.det_diagonal, ?_⟩, ?_⟩
  · intro t A
    simp
  · intro F ⟨diag, invariant⟩
    funext A
    obtain ⟨L, R, d, h⟩ := Pivot.exists_list_transvec_mul_mul_list_transvec_eq_diagonal A
    have hleft (S : List (TransvectionStruct (Fin n) K)) (B : Matrix (Fin n) (Fin n) K) :
        F ((S.map TransvectionStruct.toMatrix).prod * B) = F B := by
      induction S with
      | nil => simp
      | cons t S ih =>
        simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, (invariant t _).1, ih]
    have hright (S : List (TransvectionStruct (Fin n) K)) (B : Matrix (Fin n) (Fin n) K) :
        F (B * (S.map TransvectionStruct.toMatrix).prod) = F B := by
      induction S generalizing B with
      | nil => simp
      | cons t S ih =>
        simp only [List.map_cons, List.prod_cons, ← Matrix.mul_assoc, ih, (invariant t _).2]
    calc
      F A = F ((L.map TransvectionStruct.toMatrix).prod * A *
          (R.map TransvectionStruct.toMatrix).prod) := by rw [hright, hleft]
      _ = ∏ i, d i := h ▸ diag d
      _ = A.det := by
        have hdet := congrArg Matrix.det h
        simpa using hdet.symm
