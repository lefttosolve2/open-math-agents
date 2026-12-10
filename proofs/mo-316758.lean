-- Credit: @longvvy
import OMAStatements.S_mo_316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B _ _ hA hB i
  rw [Polynomial.coeff_mul]
  have hnn : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, 0 ≤ A.coeff x.1 * B.coeff x.2 :=
    fun x _ => mul_nonneg (hA _) (hB _)
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨x, hx, hpos⟩
    refine ⟨x.1, x.2, Finset.HasAntidiagonal.mem_antidiagonal.1 hx, ?_, ?_⟩
    · refine lt_of_le_of_ne (hA _) (fun h => ?_)
      rw [← h] at hpos
      simp at hpos
    · refine lt_of_le_of_ne (hB _) (fun h => ?_)
      rw [← h] at hpos
      simp at hpos
  · rintro ⟨j, k, hjk, hj, hk⟩
    exact ⟨(j, k), Finset.HasAntidiagonal.mem_antidiagonal.2 hjk, mul_pos hj hk⟩
