import OMAReductions.R_Erdos826_erdos_826_R1

-- Credit: @Oceanswave
/-! Prime-factorization formula for `σ 0 (n + k)` eliminating `σ`, `ℝ`, and `Set.Infinite`
(`Erdos826.erdos_826.R1.H1`). -/

open scoped ArithmeticFunction.sigma

theorem OMA.solution : OMA.R_Erdos826_erdos_826_R1.H1 := by
  rintro ⟨C, hC1, hinf⟩
  refine ⟨(C : ℝ), by exact_mod_cast (by omega : 0 < C), ?_⟩
  refine Set.infinite_of_forall_exists_gt fun N => ?_
  obtain ⟨n, hn, hdiv⟩ := hinf (N + 1)
  refine ⟨n, fun k hk => ?_, by omega⟩
  have hne0 : n + k ≠ 0 := by omega
  have hsig : σ 0 (n + k) = ∏ p ∈ (n + k).primeFactors, ((n + k).factorization p + 1) := by
    rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hne0]
    refine Finset.prod_congr rfl fun p _ => by simp
  rw [hsig]
  exact_mod_cast hdiv k hk
