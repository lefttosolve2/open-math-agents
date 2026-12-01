import OMAStatements.S_mo_316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro _ A B _ _ hA hB i
  rw [Polynomial.coeff_mul]
  have nonneg (p : ℕ × ℕ) (_ : p ∈ Finset.HasAntidiagonal.antidiagonal i) :
      0 ≤ A.coeff p.1 * B.coeff p.2 :=
    mul_nonneg (hA _) (hB _)
  refine ⟨Finset.sum_nonneg nonneg, ?_⟩
  constructor
  · intro h
    have hp : ∃ p ∈ Finset.HasAntidiagonal.antidiagonal i,
        0 < A.coeff p.1 * B.coeff p.2 := by
      by_contra! he
      exact (not_lt_of_ge (Finset.sum_nonpos he)) h
    obtain ⟨⟨j, k⟩, hmem, hpos⟩ := hp
    refine ⟨j, k, Finset.HasAntidiagonal.mem_antidiagonal.mp hmem, ?_, ?_⟩
    · exact lt_of_le_of_ne (hA j) (fun hz => by simp [← hz] at hpos)
    · exact lt_of_le_of_ne (hB k) (fun hz => by simp [← hz] at hpos)
  · rintro ⟨j, k, hij, hj, hk⟩
    exact Finset.sum_pos' nonneg ⟨(j, k), Finset.HasAntidiagonal.mem_antidiagonal.mpr hij, mul_pos hj hk⟩
