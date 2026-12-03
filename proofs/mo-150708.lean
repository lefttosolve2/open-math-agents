import OMAStatements.S_mo_150708

namespace OMA.P_mo_150708

theorem solution : type_of% @OMA.S_mo_150708.main := by
  constructor
  · intro z
    have hd1 : deriv (fun w : ℂ => w ^ 4) = fun w : ℂ => 4 * w ^ 3 := by
      funext w
      have h := (hasDerivAt_pow 4 w).deriv
      simpa using h
    rw [hd1]
    have h2 : HasDerivAt (fun w : ℂ => 4 * w ^ 3) (4 * (3 * z ^ 2)) z := by
      simpa using (hasDerivAt_pow 3 z).const_mul (4 : ℂ)
    rw [h2.deriv]
    ring
  · intro x
    rw [Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.prod_pow]

end OMA.P_mo_150708

theorem OMA.solution : type_of% @OMA.S_mo_150708.main :=
  OMA.P_mo_150708.solution
