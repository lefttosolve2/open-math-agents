import OMAStatements.S_mo_320464

theorem OMA.solution : type_of% @OMA.S_mo_320464.main := by
  intro p a b hp
  rw [Finset.card_le_one]
  intro x hx y hy
  simp only [Finset.mem_filter] at hx hy
  by_contra hne
  have hdx : (Polynomial.X - Polynomial.C x) ∣ p := Polynomial.dvd_iff_isRoot.mpr hx.2
  have hassoc : Associated (Polynomial.X - Polynomial.C x) p :=
    (Polynomial.irreducible_X_sub_C x).associated_of_dvd hp hdx
  obtain ⟨u, hu⟩ := hassoc
  have hy0 := hy.2
  rw [← hu, Polynomial.eval_mul] at hy0
  have hui : Polynomial.eval y (u : Polynomial ℤ) * Polynomial.eval y ((u⁻¹ : (Polynomial ℤ)ˣ) : Polynomial ℤ) = 1 := by
    rw [← Polynomial.eval_mul, Units.mul_inv, Polynomial.eval_one]
  have hune : Polynomial.eval y (u : Polynomial ℤ) ≠ 0 := left_ne_zero_of_mul_eq_one hui
  rcases mul_eq_zero.mp hy0 with h | h
  · simp at h
    exact hne (by linarith)
  · exact hune h
