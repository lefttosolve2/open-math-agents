import OMAStatements.S_mo_304070

open OMA.S_mo_304070 in
theorem OMA.solution : type_of% @OMA.S_mo_304070.main := by
  intro K _
  refine ⟨fun u v => ?_, fun u v w => ?_, fun u hu => ?_⟩
  · simp only [pairing]; ring
  · simp only [pairing, mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring
  · have h0 := hu ![0, 0, 0, 1]
    have h1 := hu ![0, 0, 1, 0]
    have h2 := hu ![0, 1, 0, 0]
    have h3 := hu ![1, 0, 0, 0]
    simp [pairing] at h0 h1 h2 h3
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
