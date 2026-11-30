import OMAStatements.S_mo_84165

-- Problem: the Fermat pencil of quintics (MathOverflow 84165)
-- Credit: @yhay81
-- Counterexample: ψ = -1 (so ψ⁵ = -1 ≠ 1) and z = (1, 1, 1, 1, 1): F₋₁(z) = 5 - 5 = 0 and
-- every partial derivative is 5 zᵢ⁴ - 5 ∏_{j ≠ i} zⱼ = 0.

open MvPolynomial OMA.S_mo_84165

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84165.main) := by
  intro h
  obtain ⟨i, hi⟩ := h (-1) (by norm_num) (fun _ => 1) (fun h0 => by
    have := congrFun h0 0
    norm_num at this) (by
      simp [F, Fin.sum_univ_five, Fin.prod_univ_five]
      norm_num)
  apply hi
  fin_cases i <;>
    simp [F, Fin.sum_univ_five, Fin.prod_univ_five, pderiv_X, Pi.single_apply] <;> norm_num
