import OMAStatements.S_mo_255022

open OMA.S_mo_255022


theorem OMA.solution : type_of% @OMA.S_mo_255022.main := by
  intro p q x y z h1 h2
  constructor
  · unfold S
    have h2' : p + q * y * x - x ≠ 0 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using h2
    field_simp [h1, h2']
  · unfold S
    ring
