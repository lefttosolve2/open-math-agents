import OMAStatements.S_mo_252352
import Mathlib

open Polynomial

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_252352.main) := by
  intro h
  have hfac : (X ^ 2 - 1 : ℝ[X]) = (X - C 1) * (X - C (-1)) := by
    simp only [map_neg, map_one]; ring
  have hdeg : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 * 1 := by
    rw [show (X ^ 2 - 1 : ℝ[X]) = X ^ 2 - C 1 by simp]
    exact natDegree_X_pow_sub_C
  have hcomp : (X ^ 2 - 1 : ℝ[X]).comp (-X) = X ^ 2 - 1 := by
    simp
  have hroots : (X ^ 2 - 1 : ℝ[X]).roots.card = (X ^ 2 - 1 : ℝ[X]).natDegree := by
    rw [hdeg, hfac, roots_mul, roots_X_sub_C, roots_X_sub_C]
    · simp
    · exact mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
  obtain ⟨q, -, -, hq⟩ := h 1 (X ^ 2 - 1) one_pos hdeg hcomp hroots
  have h0 := congrArg (eval 0) hq
  simp at h0
  nlinarith [mul_self_nonneg (eval 0 q)]
