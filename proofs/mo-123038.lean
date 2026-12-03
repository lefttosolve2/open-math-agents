import OMAStatements.S_mo_123038

theorem OMA.solution : type_of% @OMA.S_mo_123038.main := by
  intro x y h
  have h1 : 0 < 1 - x ^ 2 - y ^ 2 := by linarith
  have h2 : (1 - x ^ 2 - y ^ 2) ≠ 0 := h1.ne'
  have h3 : 1 + (x ^ 2 + y ^ 2) / (1 - x ^ 2 - y ^ 2) = 1 / (1 - x ^ 2 - y ^ 2) := by
    field_simp
    ring
  rw [h3]
  have h4 : (1 - y ^ 2) * (1 - x ^ 2) - (x * y) ^ 2 = 1 - x ^ 2 - y ^ 2 := by ring
  rw [h4]
  field_simp
