import OMAStatements.S_mo_183138

theorem OMA.solution : type_of% @OMA.S_mo_183138.main := by
  intro s hs h_nonneg h_antitone n
  have h_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  apply (le_div_iff₀ h_pos).mpr
  calc
    s n * ((n : ℝ) + 1) = ∑ k ∈ Finset.range (n + 1), s n := by
      simp [nsmul_eq_mul, mul_comm]
    _ ≤ ∑ k ∈ Finset.range (n + 1), s k := by
      exact Finset.sum_le_sum fun k hk => h_antitone (Finset.mem_range_succ_iff.mp hk)
    _ ≤ ∑' k, s k := hs.sum_le_tsum _ (fun k _ => h_nonneg k)
