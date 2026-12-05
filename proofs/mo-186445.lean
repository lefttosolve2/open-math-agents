import OMAStatements.S_mo_186445

theorem OMA.solution : type_of% @OMA.S_mo_186445.main := by
  intro J h
  have hdiag (k : Fin 3) : J k k < 0 := by
    let v : Fin 3 → ℝ := Pi.single k 1
    have hv : v ≠ 0 := by intro he; have := congrFun he k; simpa [v] using this
    have ht := h v hv
    classical
    fin_cases k <;> simp [v, Fin.sum_univ_three, Pi.single_apply] at ht ⊢ <;> linarith
  simp only [Fin.sum_univ_three]
  linarith [hdiag 0,hdiag 1,hdiag 2]
