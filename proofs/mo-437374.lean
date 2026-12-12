import OMAStatements.S_mo_437374

-- Problem: mo-437374
-- Credit: @Kaarssteun

theorem OMA.solution : type_of% @OMA.S_mo_437374.main := by
  intro a
  have h2 : ∀ i : Fin 3, MvPolynomial.pderiv i (2 : MvPolynomial (Fin 3) ℝ) = 0 := fun i => by
    rw [show (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 from (map_ofNat MvPolynomial.C 2).symm]
    exact MvPolynomial.pderiv_C
  have h3 : ∀ i : Fin 3, MvPolynomial.pderiv i (3 : MvPolynomial (Fin 3) ℝ) = 0 := fun i => by
    rw [show (3 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 3 from (map_ofNat MvPolynomial.C 3).symm]
    exact MvPolynomial.pderiv_C
  simp only [Fin.sum_univ_three]
  simp [MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, h2, h3]
  ring
