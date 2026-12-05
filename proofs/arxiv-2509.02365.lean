import OMAStatements.S_arxiv_2509_02365

-- Problem: arxiv-2509.02365 (statement written in this run, statements/arxiv-2509.02365.lean)
-- Credit: @julianibarz

theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02365.main := by
  intro U Q A cross act invAct φ
  have thirdMoveScalar (a b c d e : ℂˣ) :
      a * b * c * (c * d * e)⁻¹ = 1 ↔ a * b = d * e := by
    rw [mul_inv_eq_one, mul_assoc c d e, mul_comm c (d * e), mul_left_inj]
  constructor
  · rintro ⟨_, hThird, hFramed⟩
    constructor
    · intro m
      simpa only [thirdMoveScalar] using hThird m
    · intro m
      exact mul_inv_eq_one.mp (hFramed m)
  · rintro ⟨hThird, hFramed⟩
    refine ⟨fun p => ⟨mul_inv_cancel (φ p), inv_mul_cancel (φ p)⟩, ?_, ?_⟩
    · intro m
      simpa only [thirdMoveScalar] using hThird m
    · intro m
      exact mul_inv_eq_one.mpr (hFramed m)
