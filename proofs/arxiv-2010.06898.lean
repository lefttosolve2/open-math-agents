import OMAStatements.S_arxiv_2010_06898

theorem OMA.solution : type_of% @OMA.S_arxiv_2010_06898.main := by
  intro a b c d hdet hc hD x
  set D := (d - a)^2 + 4 * b * c with hDdef
  have hs : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  set s := Real.sqrt D
  have key : (c * x + d ≠ 0 ∧ (a * x + b) / (c * x + d) = x) ↔ c * x ^ 2 + (d - a) * x - b = 0 := by
    constructor
    · rintro ⟨h0, h⟩
      rw [div_eq_iff h0] at h
      linear_combination -h
    · intro h
      have h0 : c * x + d ≠ 0 := by
        intro h0
        have hx : x = -d / c := by field_simp; linarith
        rw [hx] at h
        field_simp at h
        apply hc
        nlinarith [hdet]
      refine ⟨h0, ?_⟩
      rw [div_eq_iff h0]
      linear_combination -h
  rw [key]
  have h2c : (2 * c) ≠ 0 := by positivity
  constructor
  · intro h
    have : (2 * c * x - (a - d) - s) * (2 * c * x - (a - d) + s) = 0 := by
      linear_combination (4 * c) * h - hs
    rcases mul_eq_zero.1 this with h1 | h1
    · left; field_simp; linarith
    · right; field_simp; linarith
  · rintro (h | h)
    · rw [h]; field_simp; linear_combination hs
    · rw [h]; field_simp; linear_combination hs
