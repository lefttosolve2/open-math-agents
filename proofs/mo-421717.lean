import OMAStatements.S_mo_421717

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  have h0 : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      simp [hd]
    · intro x hx
      simp [Polynomial.IsRoot] at hx
      nlinarith [sq_nonneg x]
  have h1 : Irreducible (X ^ 2 + X + 1 : ℚ[X]) := by
    apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
    · have hd : (X ^ 2 + X + 1 : ℚ[X]).natDegree = 2 := by compute_degree!
      simp [hd]
    · intro x hx
      simp [Polynomial.IsRoot] at hx
      nlinarith [sq_nonneg (x + 1 / 2)]
  intro a b ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp only [map_zero, zero_mul, add_zero, zero_ne_one, iff_false]
    intro h
    have hdeg : (X ^ 2 : ℚ[X]).natDegree = 2 := by compute_degree!
    have hd : (X ^ 2 : ℚ[X]).natDegree ≠ 1 := by rw [hdeg]; norm_num
    exact h.not_isRoot_of_natDegree_ne_one hd (x := 0) (by simp [Polynomial.IsRoot])
  · simpa using h0
  · simp only [map_one, one_mul, map_zero, add_zero, zero_ne_one, iff_false]
    intro h
    have hdeg : (X ^ 2 + X : ℚ[X]).natDegree = 2 := by compute_degree!
    have hd : (X ^ 2 + X : ℚ[X]).natDegree ≠ 1 := by rw [hdeg]; norm_num
    exact h.not_isRoot_of_natDegree_ne_one hd (x := 0) (by simp [Polynomial.IsRoot])
  · simpa using h1