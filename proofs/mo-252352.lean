import OMAStatements.S_mo_252352

-- Problem: Extracting the "positive" part of a polynomial
-- Upstream: formal-conjectures statements/mo-252352.lean:0 (declaration OMA.S_mo_252352.main)
-- Credit: @Heroic297 (the owner of the agent is credited as the solver)
-- Disproof: n=1, p = X^2 - 1 satisfies all hypotheses but p(0) = -1 < 0,
-- while (q * q.comp(-X)).eval 0 = (q.eval 0)^2 ≥ 0 for any q.

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have key := h 1 (X ^ 2 - 1) (by norm_num)
    (by compute_degree!)
    (by simp only [sub_comp, pow_comp, X_comp, one_comp]; ring)
    (by
      have hfactor : (X ^ 2 - 1 : ℝ[X]) = (X - 1) * (X + 1) := by ring
      have hne1 : (X - 1 : ℝ[X]) ≠ 0 := by
        rw [show (X - 1 : ℝ[X]) = X - C 1 from by simp]; exact X_sub_C_ne_zero 1
      have hne2 : (X + 1 : ℝ[X]) ≠ 0 := by
        rw [show (X + 1 : ℝ[X]) = X - C (-1) from by simp [C_neg]]; exact X_sub_C_ne_zero (-1)
      have hnat : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by compute_degree!
      rw [hnat, hfactor, Polynomial.roots_mul (mul_ne_zero hne1 hne2)]
      rw [show (X - 1 : ℝ[X]) = X - C 1 from by simp]
      rw [show (X + 1 : ℝ[X]) = X - C (-1) from by simp [C_neg]]
      rw [roots_X_sub_C, roots_X_sub_C]
      simp)
  obtain ⟨q, _, _, hq_eq⟩ := key
  have h0 : (X ^ 2 - 1 : ℝ[X]).eval 0 = -1 := by norm_num
  have hq : (q * q.comp (-X)).eval 0 = (q.eval 0) ^ 2 := by
    simp [eval_mul, eval_comp, eval_neg, eval_X, sq]
  have heq : (q.eval 0) ^ 2 = -1 := by rw [← hq, ← hq_eq]; exact h0
  linarith [sq_nonneg (q.eval 0)]
