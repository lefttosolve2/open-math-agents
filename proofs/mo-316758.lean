import OMAStatements.S_mo_316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B hdegA hdegB hA hB i
  rw [Polynomial.coeff_mul]
  have hnonneg : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i,
      0 ≤ A.coeff x.1 * B.coeff x.2 := by
    intro x hx
    exact mul_nonneg (hA x.1) (hB x.2)
  constructor
  · exact Finset.sum_nonneg hnonneg
  · rw [Finset.sum_pos_iff_of_nonneg hnonneg]
    constructor
    · rintro ⟨x, hx, hxpos⟩
      have hxsum : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      refine ⟨x.1, x.2, hxsum, ?_, ?_⟩
      · exact pos_of_mul_pos_left hxpos (hB x.2)
      · exact pos_of_mul_pos_right hxpos (hA x.1)
    · rintro ⟨j, k, hjk, hj, hk⟩
      refine ⟨(j, k), ?_, mul_pos hj hk⟩
      exact Finset.HasAntidiagonal.mem_antidiagonal.mpr hjk
