import OMAStatements.S_mo_316758
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316758.main := by
  intro n A B _ _ hA hB i
  rw [Polynomial.coeff_mul]
  have hnn : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal i, 0 ≤ A.coeff x.1 * B.coeff x.2 :=
    fun x _ => mul_nonneg (hA _) (hB _)
  refine ⟨Finset.sum_nonneg hnn, ?_⟩
  constructor
  · intro h
    by_contra hne
    have hz : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, A.coeff x.1 * B.coeff x.2 = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      have hx' : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases ha : 0 < A.coeff x.1
      · by_cases hb : 0 < B.coeff x.2
        · exact absurd ⟨x.1, x.2, hx', ha, hb⟩ hne
        · have : B.coeff x.2 = 0 := le_antisymm (not_lt.mp hb) (hB _)
          rw [this, mul_zero]
      · have : A.coeff x.1 = 0 := le_antisymm (not_lt.mp ha) (hA _)
        rw [this, zero_mul]
    rw [hz] at h
    exact lt_irrefl _ h
  · rintro ⟨j, k, hjk, hj, hk⟩
    have hmem : (j, k) ∈ Finset.HasAntidiagonal.antidiagonal i :=
      Finset.HasAntidiagonal.mem_antidiagonal.mpr hjk
    calc (0 : ℝ) < A.coeff j * B.coeff k := mul_pos hj hk
      _ ≤ ∑ x ∈ Finset.HasAntidiagonal.antidiagonal i, A.coeff x.1 * B.coeff x.2 :=
        Finset.single_le_sum hnn hmem
