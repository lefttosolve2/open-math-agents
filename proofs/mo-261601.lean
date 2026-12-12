import OMAStatements.S_mo_261601

open OMA.S_mo_261601

theorem OMA.solution : type_of% @OMA.S_mo_261601.main := by
  intro τ hτ
  intro a b A B η
  have h : star τ - τ ≠ 0 := by
    intro h
    have h2 := congrArg Complex.im h
    simp at h2
    linarith
  simp only [a, b, A, B, pair, diagIntegral, wedge, z₁, z₂]
  simp [Pi.smul_apply, smul_eq_mul]
  have h' : (starRingEnd ℂ) τ - τ ≠ 0 := h
  calc _ = ((starRingEnd ℂ) τ - τ) * ((starRingEnd ℂ) τ - τ)⁻¹ * (η 5 - η 3 + η 2 + η 0) := by ring
    _ = _ := by rw [mul_inv_cancel₀ h', one_mul]; ring
