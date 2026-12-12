import OMAStatements.S_mo_421717

theorem OMA.solution : type_of% @OMA.S_mo_421717.main := by
  intro a b ha hb
  rcases hb with rfl | rfl
  · constructor
    · intro h
      have hfac : (Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C (0 : ℚ) :
          Polynomial ℚ) = Polynomial.X * (Polynomial.X + Polynomial.C a) := by
        simp [pow_two, mul_add]
      rw [hfac] at h
      rcases h.isUnit_or_isUnit rfl with h1 | h2
      · have hdeg : (Polynomial.X : Polynomial ℚ).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit h1
        simp at hdeg
      · have hdeg : (Polynomial.X + Polynomial.C a : Polynomial ℚ).natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit h2
        rw [Polynomial.natDegree_X_add_C] at hdeg
        norm_num at hdeg
    · intro h
      norm_num at h
  · constructor
    · intro _
      rfl
    · intro _
      have hdeg2 : ∀ c : ℚ,
          (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C (1 : ℚ) :
            Polynomial ℚ).natDegree = 2 := by
        intro c
        compute_degree!
      have hirr : ∀ c : ℚ, (∀ x : ℚ,
          Polynomial.eval x (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C (1 : ℚ)) ≠ 0) →
          Irreducible (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C (1 : ℚ)) := by
        intro c hno
        have hmem : (Polynomial.X ^ 2 + Polynomial.C c * Polynomial.X + Polynomial.C (1 : ℚ) :
            Polynomial ℚ).natDegree ∈ Finset.Icc 1 3 := by
          rw [hdeg2 c]
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot hmem ?_
        intro x hx
        exact hno x (Polynomial.IsRoot.def.mp hx)
      rcases ha with rfl | rfl
      · apply hirr 0
        intro x hx
        simp at hx
        nlinarith [sq_nonneg x]
      · apply hirr 1
        intro x hx
        simp at hx
        nlinarith [sq_nonneg (2 * x + 1)]
