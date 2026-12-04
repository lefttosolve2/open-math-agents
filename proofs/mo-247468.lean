import OMAStatements.S_mo_247468

theorem OMA.solution : type_of% @OMA.S_mo_247468.main := by
  intro s μ hs hμ0 hμ1
  refine ⟨?_, fun w hw => ?_⟩
  · rw [div_mul_cancel₀ _ hs.ne']
    rw [show 1 - μ - 1 = -μ by ring, abs_neg, abs_of_nonneg hμ0]
  · have h1 := (abs_le.mp hw).1
    have hws : (1 - μ) ≤ w * s := by linarith
    have hw0 : (1 - μ) / s ≤ w := by rw [div_le_iff₀ hs]; linarith
    have hnn : 0 ≤ (1 - μ) / s := div_nonneg (by linarith) hs.le
    rw [abs_of_nonneg hnn, abs_of_nonneg (hnn.trans hw0)]
    exact hw0
