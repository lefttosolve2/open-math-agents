import OMAStatements.S_mo_380524

theorem OMA.solution : type_of% @OMA.S_mo_380524.main := by
  intro G inst a b ha hb hn h4
  have hai : a⁻¹ = a := by apply inv_eq_of_mul_eq_one_left; simpa [pow_two] using ha
  have hbi : b⁻¹ = b := by apply inv_eq_of_mul_eq_one_left; simpa [pow_two] using hb
  have h2 : (a*b)^2 ≠ 1 := by
    intro h
    have hab : (a*b)⁻¹ = a*b := by apply inv_eq_of_mul_eq_one_left; simpa [pow_two] using h
    apply hn
    calc
      a*b = (a*b)⁻¹ := hab.symm
      _ = b⁻¹*a⁻¹ := mul_inv_rev a b
      _ = b*a := by rw [hai,hbi]
  have horder := orderOf_eq_prime_pow (p := 2) (n := 1) h2 (by simpa using h4)
  simpa using horder