import OMAStatements.S_arxiv_2002_03417
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03417.main := by
  intro g n hg hgn
  obtain ⟨j, rfl⟩ : ∃ j, g = j + 2 := ⟨g - 2, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show j + 2 - 1 = j + 1 by omega, show m + 2 - 1 = m + 1 by omega,
    show m + 2 - 2 = m by omega, show j + 2 - 2 = j by omega]
  have h1 := Nat.choose_succ_succ' m j
  have h2 := Nat.add_one_mul_choose_eq m j
  have hpos : 0 < (m+1).choose (j+1) := Nat.choose_pos (by omega)
  have q1 : ((m+1).choose (j+1) : ℚ) = (m.choose j : ℚ) + (m.choose (j+1) : ℚ) := by
    exact_mod_cast h1
  have q2 : ((m:ℚ) + 1) * (m.choose j : ℚ) = ((m+1).choose (j+1) : ℚ) * ((j:ℚ) + 1) := by
    exact_mod_cast h2
  have hC : ((m+1).choose (j+1) : ℚ) ≠ 0 := by positivity
  have hm : ((m:ℚ) + 1) ≠ 0 := by positivity
  push_cast
  rw [div_eq_iff hC]
  have q3 : ((j:ℚ) + 2 - 1) / ((m:ℚ) + 2 - 1) * ((m+1).choose (j+1) : ℚ) = (m.choose j : ℚ) := by
    rw [show (j:ℚ) + 2 - 1 = j + 1 by ring, show (m:ℚ) + 2 - 1 = m + 1 by ring,
      div_mul_eq_mul_div, div_eq_iff hm]
    linarith
  rw [add_mul, q3]
  linarith
