import OMAStatements.S_mo_361019

open OMA.S_mo_361019 MvPolynomial

theorem OMA.solution : type_of% @OMA.S_mo_361019.main := by
  intro R _ a b
  let P : Plane R := X 0 + C a * X 1 ^ 2
  refine ⟨P, X 1 + C b * P ^ 2, rfl, rfl, ?_⟩
  simp [jacobian, P, pow_succ, pderiv_mul, Fin.reduceEq]
  <;> ring
