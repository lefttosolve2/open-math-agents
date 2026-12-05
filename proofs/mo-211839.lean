import OMAStatements.S_mo_211839

namespace OMA.P_mo_211839

theorem solution : type_of% @OMA.S_mo_211839.main := by
  intro a b c ha _ _
  refine ⟨![0, 1, 0, -c / a], ![0, 0, a, b], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t h
    have h1 := h 1
    have h2 := h 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    exact ⟨h1, (mul_eq_zero.mp h2).resolve_right ha⟩
  · simp
  · simp
  · simp
  · simp
  · simp
  · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.cons_val_three]
    field_simp [ha]
    ring

end OMA.P_mo_211839

theorem OMA.solution : type_of% @OMA.S_mo_211839.main :=
  OMA.P_mo_211839.solution
