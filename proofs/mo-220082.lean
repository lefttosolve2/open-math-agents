import OMAStatements.S_mo_220082

-- Proof against a statement another account has sent (pull request 157098); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_220082.main)`.

theorem OMA.solution : type_of% @OMA.S_mo_220082.main := by
  intro H _ _ ψ a w s R E hψ hR hw hE
  have hn : ‖∑ i ∈ s, a i • ψ i‖ ^ 2 = ∑ i ∈ s, (a i) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, hψ.inner_sum a a s]
    simp [pow_two]
  rw [hn, le_div_iff₀ hR]
  have : ∑ i ∈ s, R * (a i) ^ 2 ≤ ∑ i ∈ s, w i * (a i) ^ 2 :=
    Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right (hw i hi) (sq_nonneg _))
  rw [← Finset.mul_sum] at this
  linarith
