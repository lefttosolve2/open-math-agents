import OMAStatements.S_mo_396048

namespace MO396048

open Polynomial

theorem not_irr (p q r : ℚ[X]) (h : p = q * r) (hq : q.natDegree ≠ 0) (hr : r.natDegree ≠ 0) :
    ¬ Irreducible p := fun hp =>
  (hp.isUnit_or_isUnit h).elim (fun u => hq (natDegree_eq_zero_of_isUnit u))
    (fun u => hr (natDegree_eq_zero_of_isUnit u))

end MO396048

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  have e4 : (X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)
      = (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    rw [add_comp, pow_comp, X_comp, C_comp]
    simp only [map_ofNat]
    ring
  refine ⟨⟨irreducible_X_sub_C 1, ?_⟩, ?_, ?_, e4⟩
  · have e : (X - C 1 : ℚ[X]).comp (X ^ 2) = (X - C 1) * (X + C 1) := by
      rw [sub_comp, X_comp, C_comp]
      simp only [map_one]
      ring
    refine MO396048.not_irr _ _ _ e ?_ ?_
    · rw [natDegree_X_sub_C]
      norm_num
    · rw [natDegree_X_add_C]
      norm_num
  · have hdeg : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree!
    apply irreducible_of_degree_le_three_of_not_isRoot
    · rw [hdeg]
      decide
    · intro x hx
      simp only [IsRoot, eval_add, eval_pow, eval_X, eval_C] at hx
      nlinarith [sq_nonneg x]
  · have h1 : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have h2 : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    refine MO396048.not_irr _ _ _ e4 ?_ ?_
    · rw [h1]
      norm_num
    · rw [h2]
      norm_num
