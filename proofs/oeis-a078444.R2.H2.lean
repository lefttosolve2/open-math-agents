import OMAReductions.R_oeis_a078444_R2

theorem OMA.solution : OMA.R_oeis_a078444_R2.H2 := by
  intro a b ha hab h
  have hb : (0 : ℝ) ≤ b := le_trans ha.le hab
  have h0 : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
  have ea : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have eb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have e : Real.sqrt (a * b) = Real.sqrt a * Real.sqrt b := Real.sqrt_mul ha.le b
  have hd : (Real.sqrt b - Real.sqrt a) ^ 2 < 1 := by
    have h1 : 0 ≤ Real.sqrt b - Real.sqrt a := by linarith
    nlinarith
  rw [e]
  nlinarith
