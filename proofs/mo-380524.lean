import OMAStatements.S_mo_380524

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G _ a b ha hb hab h4
  have h2 : ¬ (a*b)^2^1 = 1 := by
    intro h
    apply hab
    have h5 : a*b*(a*b) = 1 := by simpa [pow_two] using h
    have ha' : a⁻¹ = a := (mul_eq_one_iff_eq_inv.mp (by rw [← pow_two]; exact ha)).symm
    have hb' : b⁻¹ = b := (mul_eq_one_iff_eq_inv.mp (by rw [← pow_two]; exact hb)).symm
    have h6 := mul_eq_one_iff_eq_inv.mp h5
    rw [mul_inv_rev, ha', hb'] at h6
    exact h6
  have := orderOf_eq_prime_pow (p := 2) (n := 1) h2 (by norm_num; exact h4)
  norm_num at this
  exact this
