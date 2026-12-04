import OMAStatements.S_mo_134131

-- Proof against a statement another account has sent (pull request 135099); not merged yet.

theorem OMA.solution : type_of% @OMA.S_mo_134131.main := by
  intro x y h hx
  have h1 : (1 + x) ≠ 0 := by
    intro h0; apply hx; linarith
  have hden : 1 + (y / (1 + x)) ^ 2 = 2 / (1 + x) := by
    field_simp
    linear_combination h
  have h2 : (2 : ℚ) / (1 + x) ≠ 0 := div_ne_zero two_ne_zero h1
  refine ⟨y / (1 + x), ?_, ?_⟩
  · rw [hden]
    field_simp
    linear_combination h
  · rw [hden]
    field_simp
