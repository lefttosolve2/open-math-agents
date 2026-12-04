import OMAStatements.S_mo_247468

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  constructor
  · have h1 : (1 - μ) / s * s - 1 = -μ := by field_simp [hs.ne']; ring
    rw [h1, abs_neg, abs_of_nonneg hμ0]
  · intro w hw
    have h1 : 1 - μ ≤ w * s := by
      have := (abs_le.mp hw).1
      linarith
    have hw_nn : 0 ≤ w := by
      nlinarith
    rw [abs_of_nonneg (div_nonneg (by linarith) hs.le), abs_of_nonneg hw_nn, div_le_iff₀ hs]
    exact h1
