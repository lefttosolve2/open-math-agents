import OMAStatements.S_mo_220082

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E ho hR hw hE
  have hsum : R * (∑ i ∈ s, (a i) ^ 2) ≤ ∑ i ∈ s, w i * (a i) ^ 2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg (a i))
  have hnorm : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa [pow_two] using ho.inner_sum a a s
  rw [hnorm]
  apply (le_div_iff₀ hR).2
  nlinarith