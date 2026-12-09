import OMAStatements.S_mo_160154
-- Credit: @lennyRug

theorem OMA.solution : type_of% @OMA.S_mo_160154.main := by
  intro n hn R _ _
  refine ⟨fun f => ?_⟩
  have hc : ∀ i j : Fin n, i ≠ j → f (Matrix.single i i (1 : ℂ)) = 0 := by
    intro i j hij
    have h1 : f (Matrix.single i i (1 : ℂ)) = f (Matrix.single j j 1) := by
      have a : Matrix.single i i (1 : ℂ) = Matrix.single i j 1 * Matrix.single j i 1 := by
        rw [Matrix.single_mul_single_same, mul_one]
      have b : Matrix.single j j (1 : ℂ) = Matrix.single j i 1 * Matrix.single i j 1 := by
        rw [Matrix.single_mul_single_same, mul_one]
      rw [a, b, map_mul, map_mul, mul_comm]
    have h2 : f (Matrix.single i i (1 : ℂ)) * f (Matrix.single j j 1) = 0 := by
      rw [← map_mul, Matrix.single_mul_single_of_ne (h := hij), map_zero]
    have h3 : f (Matrix.single i i (1 : ℂ)) =
        f (Matrix.single i i 1) * f (Matrix.single i i 1) := by
      rw [← map_mul, Matrix.single_mul_single_same, mul_one]
    rw [h3]
    nth_rewrite 2 [h1]
    exact h2
  have hne : ∀ i : Fin n, ∃ j : Fin n, i ≠ j := by
    intro i
    by_cases h : i.val = 0
    · exact ⟨⟨1, by omega⟩, fun e => by have := congrArg Fin.val e; simp at this; omega⟩
    · exact ⟨⟨0, by omega⟩, fun e => h (by rw [e])⟩
  have hsum := congrArg f (Matrix.matrix_eq_sum_single (1 : Matrix (Fin n) (Fin n) ℂ))
  rw [map_one, map_sum] at hsum
  have hz : (∑ i : Fin n, f (∑ j : Fin n,
      Matrix.single i j ((1 : Matrix (Fin n) (Fin n) ℂ) i j))) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq]
      obtain ⟨j, hj⟩ := hne i
      exact hc i j hj
    · rw [Matrix.one_apply_ne hij, Matrix.single_zero, map_zero]
  rw [hz] at hsum
  exact one_ne_zero hsum
