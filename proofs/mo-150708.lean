import OMAStatements.S_mo_150708

theorem OMA.solution : type_of% @OMA.S_mo_150708.main := by
  constructor
  · intro z
    have h (w : ℂ) : deriv (fun v : ℂ => v ^ 4) w = 4 * w ^ 3 := by
      simpa using (deriv_pow_field (𝕜 := ℂ) (x := w) 4)
    rw [show deriv (fun w : ℂ => w ^ 4) = (fun w => 4 * w ^ 3) from funext h]
    have he : (4 : ℂ) * (3 * z ^ 2) = 12 * z ^ 2 := by ring
    simpa [he] using (((hasDerivAt_id z).pow 3).const_mul (4 : ℂ)).deriv
  · intro x
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow]
