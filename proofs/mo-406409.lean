import OMAStatements.S_mo_406409

open scoped BigOperators InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_mo_406409.main := by
  classical
  intro n X v lam t hX hv ht ht₁ heig
  let S := Finset.univ.filter (fun i : Fin n => t ≤ |⟪v, X i⟫_ℝ|)
  let D := Finset.univ \ S
  have he : (∑ i, ⟪v, X i⟫_ℝ ^ 2) = lam := by
    have h := congrArg (fun w => ⟪v, w⟫_ℝ) heig
    simpa [inner_sum, real_inner_smul_right, pow_two, real_inner_self_eq_norm_sq, hv] using h
  have hsplit : (∑ i ∈ D, ⟪v, X i⟫_ℝ ^ 2) +
      (∑ i ∈ S, ⟪v, X i⟫_ℝ ^ 2) = lam := by
    rw [Finset.sum_sdiff (Finset.subset_univ _), he]
  have hlow : (∑ _i ∈ S, t ^ 2) ≤ ∑ i ∈ S, ⟪v, X i⟫_ℝ ^ 2 := by
    apply Finset.sum_le_sum
    intro i hi
    have h : t ≤ |⟪v, X i⟫_ℝ| := (Finset.mem_filter.1 hi).2
    calc
      t ^ 2 ≤ |⟪v, X i⟫_ℝ| ^ 2 := (sq_le_sq₀ ht (abs_nonneg _)).2 h
      _ = _ := sq_abs _
  refine ⟨S.card, ?_, ?_, ?_⟩
  · have hS : (S : Set (Fin n)) = {i | t ≤ |⟪v, X i⟫_ℝ|} := by
      ext i
      simp [S]
    rw [← hS, Set.ncard_coe_finset]
  · have hd : 0 ≤ ∑ i ∈ D, ⟪v, X i⟫_ℝ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simp only [Finset.sum_const, nsmul_eq_mul] at hlow
    nlinarith
  · have hs : (∑ i ∈ S, ⟪v, X i⟫_ℝ ^ 2) ≤ ∑ _i ∈ S, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := abs_real_inner_le_norm v (X i)
      rw [hv, hX i, one_mul] at h
      simpa only [sq_abs, one_pow] using (sq_le_sq₀ (abs_nonneg _) zero_le_one).2 h
    have hd : (∑ i ∈ D, ⟪v, X i⟫_ℝ ^ 2) ≤ ∑ _i ∈ D, t ^ 2 := by
      apply Finset.sum_le_sum
      intro i hi
      have h : |⟪v, X i⟫_ℝ| ≤ t := by
        have := (Finset.mem_sdiff.1 hi).2
        simpa [S, not_le, le_of_lt] using (lt_of_not_ge
          (fun ht => this (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩))).le
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ht).2 h
    have hc : D.card = n - S.card := by
      simp [D, Finset.card_sdiff_of_subset (Finset.subset_univ S)]
    have hc' : (D.card : ℝ) = n - (S.card : ℝ) := by
      rw [hc, Nat.cast_sub]
      simpa using Finset.card_le_card (Finset.subset_univ S)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at hs hd
    rw [hc'] at hd
    nlinarith
