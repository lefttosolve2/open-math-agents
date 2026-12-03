import OMAStatements.S_arxiv_2607_28614

open OMA.S_arxiv_2607_28614 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_28614.main := by
  intro p l t s hp hl ht hs x
  obtain ⟨hp0, hp1⟩ := hp
  have hts : t + s ≠ 0 := by positivity
  have hD : t + s - (2 * p - 1) * t ≠ 0 := by nlinarith
  have e0 : ∀ y : Fin 2 → ℝ, (Matrix.mulVec (driftMatrix p t s) y + driftOffset l t s) 0 =
      ((2 * p - 1) * t / (t + s) - 1) * y 0 + (2 * l - 1) * t * s / (t + s) := by
    intro y
    simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have e1 : ∀ y : Fin 2 → ℝ, (Matrix.mulVec (driftMatrix p t s) y + driftOffset l t s) 1 =
      (2 * p - 1) * s / (t + s) * y 0 - y 1 + (2 * l - 1) * s ^ 2 / (t + s) := by
    intro y
    simp [driftMatrix, driftOffset, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    ring
  constructor
  · intro h
    have h0 := e0 x
    have h1 := e1 x
    rw [h] at h0 h1
    simp only [Pi.zero_apply] at h0 h1
    have hx0 : x 0 = (2 * l - 1) * t * s / (t + s - (2 * p - 1) * t) := by
      rw [eq_div_iff hD]
      field_simp at h0
      linarith
    have hx1 : x 1 = (2 * l - 1) * s ^ 2 / (t + s - (2 * p - 1) * t) := by
      have hx1' : x 1 = (2 * p - 1) * s / (t + s) * x 0 + (2 * l - 1) * s ^ 2 / (t + s) := by
        linarith
      rw [hx1', hx0]
      field_simp
      ring
    ext i
    fin_cases i
    · simpa using hx0
    · simpa using hx1
  · intro h
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue]
      rw [e0, h]
      simp
      field_simp
      ring
    · simp only [Fin.mk_one, Fin.isValue]
      rw [e1, h]
      simp
      field_simp
      ring
