import OMAStatements.S_arxiv_2002_03417

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_03417.main := by
  intro g n hg hgn
  obtain ⟨j, rfl⟩ : ∃ j, g = j + 2 := ⟨g - 2, by omega⟩
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 2 := ⟨n - 2, by omega⟩
  have e1 : M + 2 - 2 = M := by omega
  have e2 : j + 2 - 1 = j + 1 := by omega
  have e3 : j + 2 - 2 = j := by omega
  have e4 : M + 2 - 1 = M + 1 := by omega
  rw [e1, e2, e3, e4]
  have hpas : ((M + 1).choose (j + 1) : ℚ) = (M.choose j : ℚ) + (M.choose (j + 1) : ℚ) := by
    rw [Nat.choose_succ_succ]; push_cast; ring
  have hmul : ((M + 1 : ℕ) : ℚ) * (M.choose j : ℚ) = ((M + 1).choose (j + 1) : ℚ) * ((j + 1 : ℕ) : ℚ) := by
    exact_mod_cast Nat.add_one_mul_choose_eq M j
  have hpos : (0 : ℚ) < ((M + 1).choose (j + 1) : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hM : (0 : ℚ) < ((M + 2 : ℕ) : ℚ) - 1 := by push_cast; linarith
  rw [div_eq_iff hpos.ne']
  push_cast at hmul hM ⊢
  have hM' : ((M : ℚ) + 2 - 1) = (M : ℚ) + 1 := by ring
  have hM1 : (0 : ℚ) < (M : ℚ) + 1 := by linarith
  rw [hM']
  have hA : ((j : ℚ) + 1) / ((M : ℚ) + 1) * ((M + 1).choose (j + 1) : ℚ) = (M.choose j : ℚ) := by
    rw [div_mul_eq_mul_div, div_eq_iff hM1.ne']
    linarith [hmul]
  have hj' : ((j : ℚ) + 2 - 1) = (j : ℚ) + 1 := by ring
  rw [add_mul, hj', hA, hpas]
  ring
