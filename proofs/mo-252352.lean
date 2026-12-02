import OMAStatements.S_mo_252352
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hfac : (Polynomial.X ^ 2 - 1 : Polynomial ℝ)
      = (Polynomial.X - Polynomial.C 1) * (Polynomial.X - Polynomial.C (-1)) := by
    simp only [map_neg, map_one]
    ring
  have hne : (Polynomial.X - Polynomial.C (1 : ℝ)) * (Polynomial.X - Polynomial.C (-1)) ≠ 0 :=
    mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hdeg : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).natDegree = 2 * 1 := by
    rw [show (Polynomial.X ^ 2 - 1 : Polynomial ℝ) = Polynomial.X ^ 2 - Polynomial.C 1 by simp]
    exact Polynomial.natDegree_X_pow_sub_C
  have hcomp : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).comp (-Polynomial.X)
      = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp, Polynomial.one_comp, neg_sq]
  have hroots : (Polynomial.X ^ 2 - 1 : Polynomial ℝ).roots.card
      = (Polynomial.X ^ 2 - 1 : Polynomial ℝ).natDegree := by
    rw [hdeg, hfac, Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  obtain ⟨q, -, -, hpq⟩ := h 1 (Polynomial.X ^ 2 - 1) one_pos hdeg hcomp hroots
  have h0 := congrArg (Polynomial.eval 0) hpq
  simp [Polynomial.eval_comp] at h0
  nlinarith [mul_self_nonneg (Polynomial.eval 0 q)]
