import OMAStatements.S_mo_421717
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  have hnu : ¬ IsUnit (X : ℚ[X]) := Polynomial.not_isUnit_X
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [map_zero, zero_mul, add_zero]
    refine ⟨fun h => ?_, fun h => by norm_num at h⟩
    exact absurd (h.isUnit_or_isUnit (pow_two X)) (by simp [hnu])
  · simp only [map_zero, zero_mul, add_zero, map_one]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hm : (X ^ 2 + 1 : ℚ[X]).Monic := by monicity!
    have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem (fun r hr => ?_)
    rw [mem_roots hm.ne_zero, IsRoot, eval_add, eval_pow, eval_X, eval_one] at hr
    nlinarith [sq_nonneg r]
  · simp only [map_one, one_mul, map_zero, add_zero]
    refine ⟨fun h => ?_, fun h => by norm_num at h⟩
    have e : (X ^ 2 + X : ℚ[X]) = X * (X + 1) := by ring
    rw [e] at h
    have hnu2 : ¬ IsUnit (X + 1 : ℚ[X]) := by
      intro hu
      have := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h1 : (X + 1 : ℚ[X]).natDegree = 1 := by compute_degree!
      omega
    exact absurd (h.isUnit_or_isUnit rfl) (by simp [hnu, hnu2])
  · simp only [map_one, one_mul]
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hm : (X ^ 2 + X + 1 : ℚ[X]).Monic := by monicity!
    have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
    rw [Polynomial.Monic.irreducible_iff_roots_eq_zero_of_degree_le_three hm (by omega) (by omega)]
    refine Multiset.eq_zero_of_forall_notMem (fun r hr => ?_)
    rw [mem_roots hm.ne_zero, IsRoot, eval_add, eval_add, eval_pow, eval_X, eval_one] at hr
    nlinarith [sq_nonneg (r + 1 / 2)]
