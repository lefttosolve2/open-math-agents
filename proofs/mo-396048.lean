import OMAStatements.S_mo_396048

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_396048.main := by
  have hX1 : ¬ IsUnit (X - C (1 : ℚ) : ℚ[X]) := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_sub_C] at h
    exact one_ne_zero h
  have hX2 : ¬ IsUnit (X + C (1 : ℚ) : ℚ[X]) := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    rw [natDegree_X_add_C] at h
    exact one_ne_zero h
  have hq1 : ¬ IsUnit (X ^ 2 + C 2 * X + C 2 : ℚ[X]) := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    have h2 : (X ^ 2 + C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega
  have hq2 : ¬ IsUnit (X ^ 2 - C 2 * X + C 2 : ℚ[X]) := by
    intro hu
    have h := natDegree_eq_zero_of_isUnit hu
    have h2 : (X ^ 2 - C 2 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    omega
  have hcomp1 : ((X - C (1 : ℚ)).comp (X ^ 2)) = (X - C 1) * (X + C 1) := by
    rw [Polynomial.comp]
    simp
    ring
  have hcomp2 : ((X ^ 2 + C 4 : ℚ[X]).comp (X ^ 2)) =
      (X ^ 2 + C 2 * X + C 2) * (X ^ 2 - C 2 * X + C 2) := by
    rw [Polynomial.comp]
    simp
    simp only [C_ofNat]
    ring
  have hdeg : (X ^ 2 + C 4 : ℚ[X]).natDegree = 2 := by compute_degree!
  have hne : (X ^ 2 + C 4 : ℚ[X]) ≠ 0 := by
    intro h
    rw [h] at hdeg
    simp at hdeg
  have hirr : Irreducible (X ^ 2 + C 4 : ℚ[X]) := by
    rw [irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
    rw [roots_eq_zero_iff_isRoot_eq_bot hne]
    funext x
    simp [Polynomial.IsRoot]
    nlinarith [sq_nonneg x]
  refine ⟨⟨irreducible_X_sub_C 1, ?_⟩, hirr, ?_, ?_⟩
  · rw [hcomp1]
    intro h
    exact h.isUnit_or_isUnit rfl |>.elim hX1 hX2
  · rw [hcomp2]
    intro h
    exact h.isUnit_or_isUnit rfl |>.elim hq1 hq2
  · exact hcomp2
