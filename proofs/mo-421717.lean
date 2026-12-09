import OMAStatements.S_mo_421717

open OMA.S_mo_421717


theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  rcases hb with hb | hb
  · subst b
    constructor
    · intro h
      exfalso
      have hfac : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C (0 : ℚ) : Polynomial ℚ) =
          Polynomial.X * (Polynomial.X + Polynomial.C a) := by
        simp only [Polynomial.C_0, add_zero]
        ring
      rcases h.isUnit_or_isUnit hfac with hx | hx
      · exact Polynomial.not_isUnit_X hx
      · exact Polynomial.not_isUnit_X_add_C a hx
    · intro h
      norm_num at h
  · subst b
    constructor
    · intro _
      norm_num
    · intro _
      have hdeg : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C (1 : ℚ) : Polynomial ℚ).natDegree = 2 := by
        have h := Polynomial.natDegree_quadratic (a := (1 : ℚ)) (b := a) (c := (1 : ℚ)) (by norm_num)
        simpa using h
      rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
      rw [Polynomial.roots_eq_zero_iff_isRoot_eq_bot (by
        intro hp0
        rw [hp0, Polynomial.natDegree_zero] at hdeg
        omega)]
      funext x
      simp only [Polynomial.IsRoot, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rcases ha with rfl | rfl
      · norm_num
        nlinarith [sq_nonneg x]
      · norm_num
        nlinarith [sq_nonneg (x + 1 / 2)]
