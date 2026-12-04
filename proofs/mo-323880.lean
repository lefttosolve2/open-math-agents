import OMAStatements.S_mo_323880

theorem OMA.solution : type_of% @OMA.S_mo_323880.main := by
  intro u p q f rho E hb hp hq h
  have h0 : (fun t => u t 0) = fun _ : ℝ => (0 : ℝ) := funext fun t => (hb t).1
  have h1 : (fun t => u t 1) = fun _ : ℝ => (0 : ℝ) := funext fun t => (hb t).2
  have hinit : u 0 = p := funext hp
  have e0 := hq 0
  have e1 := hq 1
  have f0 := h 0
  have f1 := h 1
  rw [h0, deriv_const] at e0
  rw [h1, deriv_const] at e1
  simp only [h0, hinit, deriv_const', deriv_const, mul_zero, zero_sub, neg_mul] at f0
  simp only [h1, hinit, deriv_const', deriv_const, mul_zero, zero_sub, neg_mul] at f1
  exact ⟨e0.symm, e1.symm, by simpa only [neg_mul] using f0.symm,
    by simpa only [neg_mul] using f1.symm⟩
