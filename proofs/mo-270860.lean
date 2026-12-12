import OMAStatements.S_mo_270860

theorem OMA.solution : type_of% @OMA.S_mo_270860.main := by
  intro a b ha lam hlam
  refine ⟨?_, ?_⟩
  · intro hv
    have h0 := congr_fun hv 0
    simp only [Pi.zero_apply, Matrix.cons_val_zero, mul_eq_zero, Complex.I_ne_zero,
      Complex.ofReal_eq_zero, false_or] at h0
    exact ha h0
  · ext i
    fin_cases i
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct]
      ring
    · simp [OMA.S_mo_270860.M, Matrix.mulVec, dotProduct]
      calc Complex.I * (b : ℂ) * (Complex.I * (a : ℂ))
        _ = (Complex.I * Complex.I) * (a : ℂ) * (b : ℂ) := by ring
        _ = (-1) * (a : ℂ) * (b : ℂ) := by rw [Complex.I_mul_I]
        _ = lam * lam := by linear_combination -hlam
