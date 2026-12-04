import OMAStatements.S_mo_361019

open OMA.S_mo_361019 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  let P : Plane R := X 0 + C a * X 1 ^ 2
  let Q : Plane R := X 1 + C b * P ^ 2
  refine ⟨P, Q, rfl, rfl, ?_⟩
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hP : pderiv 0 P = 1 := by simp [P, pow_two, pderiv_mul, pderiv_X_of_ne h10]
  have hQ₀ : pderiv 0 Q = C b * (P * pderiv 0 P + P * pderiv 0 P) := by
    simp [Q, pow_two, pderiv_mul, pderiv_X_of_ne h10, add_comm]
  have hQ₁ : pderiv 1 Q = 1 + C b * (P * pderiv 1 P + P * pderiv 1 P) := by
    simp [Q, pow_two, pderiv_mul, add_comm]
  rw [jacobian, hQ₀, hQ₁, hP, map_one]
  ring
