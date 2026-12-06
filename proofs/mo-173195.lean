import OMAStatements.S_mo_173195

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have hfun : (fun n : ℕ => (1 : ℝ) ^ (n * (n + 1) / 2) *
      (∏ i ∈ Finset.range n, (1 + (1 : ℝ) ^ (i + 1))) * u ^ n) =
      fun n : ℕ => (2 * u) ^ n := by
    ext n
    norm_num [mul_pow]
  rw [hfun]
  exact hasSum_geometric_of_norm_lt_one hu
