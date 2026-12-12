import OMAStatements.S_mo_316758
import Mathlib

namespace OMA.P316758

theorem aux (A B : Polynomial ℝ)
    (hA : ∀ i, 0 ≤ A.coeff i) (hB : ∀ i, 0 ≤ B.coeff i) (i : ℕ) :
    0 ≤ (A * B).coeff i ∧
      (0 < (A * B).coeff i ↔
        ∃ j k, j + k = i ∧ 0 < A.coeff j ∧ 0 < B.coeff k) := by
  rw [Polynomial.coeff_mul]
  have hnn : ∀ x : ℕ × ℕ, x ∈ Finset.HasAntidiagonal.antidiagonal i → (0:ℝ) ≤ A.coeff x.1 * B.coeff x.2 :=
    fun x _ => mul_nonneg (hA _) (hB _)
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  rw [Finset.sum_pos_iff_of_nonneg hnn]
  constructor
  · rintro ⟨x, hx, hpos⟩
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine ⟨x.1, x.2, hx, ?_, ?_⟩
    · exact lt_of_le_of_ne (hA _) (fun h => by rw [← h] at hpos; simp at hpos)
    · exact lt_of_le_of_ne (hB _) (fun h => by rw [← h] at hpos; simp at hpos)
  · rintro ⟨j, k, hjk, hj, hk⟩
    exact ⟨(j, k), Finset.HasAntidiagonal.mem_antidiagonal.mpr hjk, mul_pos hj hk⟩

end OMA.P316758

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B _ _ hA hB i
  exact OMA.P316758.aux A B hA hB i
