import OMAStatements.S_arxiv_2607_28614

open OMA.S_arxiv_2607_28614 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp hl ht hs x
  obtain ⟨hp0, hp1⟩ := hp
  have hts : t + s ≠ 0 := by linarith
  have hD : t + s - (2 * p - 1) * t ≠ 0 := by nlinarith
  have hD2 : s + t * 2 - t * p * 2 ≠ 0 := by nlinarith
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp [driftMatrix, driftOffset, dotProduct, Fin.sum_univ_two] at h0 h1
    have e0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD]
      field_simp at h0
      linarith
    have e1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD]
      rw [e0] at h1
      field_simp at h1
      apply mul_left_cancel₀ hts
      linear_combination -h1
    ext i; fin_cases i <;> simp [e0, e1]
  · rintro rfl
    generalize hDD : t + s - (2 * p - 1) * t = D at hD ⊢
    have hDe : s = D - t + (2 * p - 1) * t := by linarith
    ext i; fin_cases i
    · simp [driftMatrix, driftOffset]
      field_simp
      subst hDe
      ring
    · simp [driftMatrix, driftOffset]
      field_simp
      subst hDe
      ring
