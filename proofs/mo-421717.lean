import OMAStatements.S_mo_421717
import Mathlib

open Polynomial

theorem P421717.notirr (p q : ℚ[X]) (hp : 0 < p.natDegree) (hq : 0 < q.natDegree) :
    ¬ Irreducible (p * q) := by
  intro h
  rcases h.isUnit_or_isUnit rfl with h1 | h1
  · exact Polynomial.not_isUnit_of_natDegree_pos p hp h1
  · exact Polynomial.not_isUnit_of_natDegree_pos q hq h1

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [map_zero, zero_mul, add_zero, zero_ne_one, iff_false]
    rw [pow_two]
    exact P421717.notirr _ _ (by simp) (by simp)
  · simp only [map_zero, zero_mul, add_zero, map_one, iff_true]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      rw [this]; decide
    · intro x hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
      nlinarith [sq_nonneg x]
  · simp only [map_zero, map_one, one_mul, add_zero, zero_ne_one, iff_false]
    rw [show (X ^ 2 + X : ℚ[X]) = X * (X + 1) by ring]
    exact P421717.notirr _ _ (by simp) (by have : (X + 1 : ℚ[X]).natDegree = 1 := (by compute_degree!); omega)
  · simp only [map_one, one_mul, iff_true]
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      rw [this]; decide
    · intro x hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
      nlinarith [sq_nonneg (x + 1/2)]
