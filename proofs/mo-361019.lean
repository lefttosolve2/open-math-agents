import OMAStatements.S_mo_361019

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  let P : OMA.S_mo_361019.Plane R := MvPolynomial.X 0 + MvPolynomial.C a * MvPolynomial.X 1 ^ 2
  let Q : OMA.S_mo_361019.Plane R := MvPolynomial.X 1 + MvPolynomial.C b * P ^ 2
  refine ⟨P, Q, rfl, rfl, ?_⟩
  have hP0 : MvPolynomial.pderiv 0 P = 1 := by
    simp [P, map_add, map_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C]
  have hQ0 : MvPolynomial.pderiv 0 Q = MvPolynomial.C b * (2 * P * MvPolynomial.pderiv 0 P) := by
    simp [Q, map_add, map_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, pow_two]
    ring
  have hQ1 : MvPolynomial.pderiv 1 Q = 1 + MvPolynomial.C b * (2 * P * MvPolynomial.pderiv 1 P) := by
    simp [Q, map_add, map_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_C, pow_two]
    ring
  unfold OMA.S_mo_361019.jacobian
  rw [hQ0, hQ1, hP0]
  simp only [map_one]
  ring
