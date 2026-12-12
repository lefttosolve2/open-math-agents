import OMAStatements.S_mo_396048

open Polynomial

lemma mo396048_comp_linear_factor :
    ((X - C 1 : ℚ[X]).comp (X ^ 2)) = (X - C 1) * (X + C 1) := by
  simp
  ring

lemma mo396048_comp_quad_factor :
    ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2)) := by
  simp [C_ofNat]
  ring

lemma mo396048_X_sub_C_notunit : ¬ IsUnit (X - C 1 : ℚ[X]) := by
  apply Polynomial.not_isUnit_of_natDegree_pos
  rw [natDegree_X_sub_C]
  norm_num

lemma mo396048_X_add_C_notunit : ¬ IsUnit (X + C 1 : ℚ[X]) := by
  apply Polynomial.not_isUnit_of_natDegree_pos
  rw [natDegree_X_add_C]
  norm_num

lemma mo396048_comp_linear_not_irreducible :
    ¬ Irreducible ((X - C 1 : ℚ[X]).comp (X ^ 2)) := by
  intro hi
  rcases hi.isUnit_or_isUnit mo396048_comp_linear_factor with hu | hu
  · exact mo396048_X_sub_C_notunit hu
  · exact mo396048_X_add_C_notunit hu

lemma mo396048_quad_irreducible : Irreducible (X ^ 2 + C 4 : ℚ[X]) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_X_pow_add_C]
    simp
  · intro x hx
    rw [Polynomial.IsRoot.def] at hx
    have heval : (X ^ 2 + C 4 : ℚ[X]).eval x = x ^ 2 + 4 := by simp
    rw [heval] at hx
    nlinarith [sq_nonneg x]

lemma mo396048_factor_plus_notunit :
    ¬ IsUnit (X ^ 2 + C 2 * X + C 2 : ℚ[X]) := by
  have hdeg : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by
    rw [C_ofNat]
    compute_degree!
  exact Polynomial.not_isUnit_of_natDegree_pos _ (by rw [hdeg]; norm_num)

lemma mo396048_factor_minus_notunit :
    ¬ IsUnit (X ^ 2 - C 2 * X + C 2 : ℚ[X]) := by
  have hdeg : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by
    rw [C_ofNat]
    compute_degree!
  exact Polynomial.not_isUnit_of_natDegree_pos _ (by rw [hdeg]; norm_num)

lemma mo396048_comp_quad_not_irreducible :
    ¬ Irreducible ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) := by
  intro hi
  rcases hi.isUnit_or_isUnit mo396048_comp_quad_factor with hu | hu
  · exact mo396048_factor_plus_notunit hu
  · exact mo396048_factor_minus_notunit hu

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  constructor
  · constructor
    · exact irreducible_X_sub_C 1
    · exact mo396048_comp_linear_not_irreducible
  · constructor
    · exact mo396048_quad_irreducible
    · constructor
      · exact mo396048_comp_quad_not_irreducible
      · exact mo396048_comp_quad_factor
