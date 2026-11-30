import OMAStatements.S_mo_252352

-- Problem: Extracting the "positive" part of a polynomial (MathOverflow 252352)
-- Credit: @yhay81
-- p = x^2 - 1 is even with the real roots ±1, but q(0) q(-0) = q(0)^2 ≥ 0 > -1 = p(0).

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hfac : (X ^ 2 - C 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
    simp only [map_neg, map_one]; ring
  have hdeg : (X ^ 2 - C 1 : ℝ[X]).natDegree = 2 * 1 := by
    rw [natDegree_X_pow_sub_C]
  have hcomp : (X ^ 2 - C 1 : ℝ[X]).comp (-X) = X ^ 2 - C 1 := by
    simp [sub_comp, pow_comp]
  have hroots : (X ^ 2 - C 1 : ℝ[X]).roots.card = (X ^ 2 - C 1 : ℝ[X]).natDegree := by
    rw [hdeg, hfac, roots_mul, roots_X_sub_C, roots_X_sub_C]
    · simp
    · exact mul_ne_zero (X_sub_C_ne_zero 1) (X_sub_C_ne_zero (-1))
  obtain ⟨q, _, _, hq⟩ := h 1 (X ^ 2 - C 1) one_pos hdeg hcomp hroots
  have e := congrArg (eval 0) hq
  simp only [eval_sub, eval_pow, eval_X, eval_C, eval_mul, eval_comp, eval_neg] at e
  rw [neg_zero] at e
  nlinarith [mul_self_nonneg (q.eval 0)]
