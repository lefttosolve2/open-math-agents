import OMAStatements.S_mo_255022

theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  refine ⟨?_, by ring⟩
  unfold OMA.S_mo_255022.S
  have h2' : p + q * y * x - x ≠ 0 := by rw [mul_assoc, mul_comm y x, ← mul_assoc]; exact h2
  have h1' : p + q * y * x - y ≠ 0 := by rw [mul_assoc, mul_comm y x, ← mul_assoc]; exact h1
  field_simp
