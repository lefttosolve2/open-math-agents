import OMAStatements.S_mo_41520

 theorem OMA.solution : type_of% @OMA.S_mo_41520.main := by
  intro S inst σ E M hE hM
  classical
  have hsum : (∑ s, Real.exp (E s) * M s) = 0 := by
    have hh := Equiv.sum_comp σ (fun s => Real.exp (E s) * M s)
    simp only [hE, hM, mul_neg, Finset.sum_neg_distrib] at hh
    linarith
  have hd : HasDerivAt (fun h : ℝ => ∑ s, Real.exp (E s + h * M s))
      (∑ s, Real.exp (E s) * M s) 0 := by
    apply HasDerivAt.fun_sum
    intro s hs
    have hs := ((hasDerivAt_const 0 (E s)).add ((hasDerivAt_id 0).mul_const (M s))).exp
    simpa [mul_comm] using hs
  simpa [hsum] using hd