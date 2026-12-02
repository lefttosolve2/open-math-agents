import OMAStatements.S_mo_396048

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  have hcomp1 : (X - C 1 : ℚ[X]).comp (X ^ 2) = X ^ 2 - C 1 := by simp
  have hcomp2 : (X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) = (X ^ 2) ^ 2 + C 4 := by simp
  have h2 : (C 2 : ℚ[X]) = 2 := map_ofNat C 2
  have h4 : (C 4 : ℚ[X]) = 4 := map_ofNat C 4
  have hfac : (X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    rw [hcomp2, h2, h4]; ring
  refine ⟨⟨irreducible_X_sub_C 1, ?_⟩, ?_, ?_, hfac⟩
  · rw [hcomp1]
    intro hirr
    have hroot : (X ^ 2 - C 1 : ℚ[X]).IsRoot 1 := by simp
    have := degree_eq_one_of_irreducible_of_root hirr hroot
    rw [degree_X_pow_sub_C (by norm_num)] at this
    norm_num at this
  · have hdeg : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by
      compute_degree!
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by simp [hdeg]) (by simp [hdeg])]
    refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
    have h0 : (X ^ 2 + C 4 : ℚ[X]) ≠ 0 := by
      intro h; rw [h] at hdeg; simp at hdeg
    rw [mem_roots h0] at hx
    simp at hx
    nlinarith [sq_nonneg x]
  · rw [hfac]
    intro hirr
    have d1 : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have d2 : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    rcases hirr.isUnit_or_isUnit rfl with h | h
    · have := natDegree_eq_zero_of_isUnit h; omega
    · have := natDegree_eq_zero_of_isUnit h; omega
