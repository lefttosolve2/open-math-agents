import OMAStatements.S_mo_220082

namespace OMA.P_mo_220082

open scoped RealInnerProductSpace

theorem solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E horth hR hw hE
  have hsq : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        real_inner_self_eq_norm_sq, horth.1 i]
      ring
    · intro j _ hji
      rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, horth.2 (Ne.symm hji),
        mul_zero, mul_zero]
    · intro hni
      exact absurd hi hni
  rw [hsq, le_div_iff₀ hR, mul_comm, Finset.mul_sum]
  calc ∑ i ∈ s, R * a i ^ 2 ≤ ∑ i ∈ s, w i * a i ^ 2 :=
        Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _)
    _ ≤ E := hE

end OMA.P_mo_220082

theorem OMA.solution : type_of% @OMA.S_mo_220082.main :=
  OMA.P_mo_220082.solution
