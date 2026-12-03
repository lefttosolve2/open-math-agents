import OMAStatements.S_mo_153154

theorem OMA.solution : type_of% @OMA.S_mo_153154.main := by
  intro n C hn hC h
  have hs : Real.sqrt (n ^ 3) = n * Real.sqrt n := by
    rw [show n ^ 3 = n ^ 2 * n by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hn.le]
  rw [hs] at h
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hss : Real.sqrt n * Real.sqrt n = n := Real.mul_self_sqrt hn.le
  -- n^2/2 ≤ C n √n gives √n ≤ 2C
  have h2 : Real.sqrt n ≤ 2 * C := by
    by_contra hlt0
    have hlt := lt_of_not_ge hlt0
    have : C * (n * Real.sqrt n) < n ^ 2 / 2 := by
      have e : n ^ 2 / 2 = (n * Real.sqrt n) * (Real.sqrt n / 2) := by
        rw [show n ^ 2 = n * (Real.sqrt n * Real.sqrt n) by rw [hss]; ring]
        ring
      rw [e, mul_comm C]
      apply mul_lt_mul_of_pos_left (by linarith) (by positivity)
    linarith
  nlinarith [hss, h2, hsq]
