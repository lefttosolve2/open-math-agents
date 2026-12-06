import OMAStatements.S_mo_173195

open scoped BigOperators

private lemma mo173195_prod_two (n : ℕ) :
    (∏ i ∈ Finset.range n, (1 + (1 : ℝ) ^ (i + 1))) = 2 ^ n := by
  simp
  norm_num

private lemma mo173195_term (u : ℝ) (n : ℕ) :
    (1 : ℝ) ^ (n * (n + 1) / 2) *
      (∏ i ∈ Finset.range n, (1 + (1 : ℝ) ^ (i + 1))) * u ^ n = (2 * u) ^ n := by
  rw [mo173195_prod_two n, mul_pow]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_173195.main := by
  intro u hu
  have hfun : (fun n : ℕ =>
      (1 : ℝ) ^ (n * (n + 1) / 2) *
        (∏ i ∈ Finset.range n, (1 + (1 : ℝ) ^ (i + 1))) * u ^ n) =
      fun n : ℕ => (2 * u) ^ n := by
    funext n
    exact mo173195_term u n
  rw [hfun]
  exact hasSum_geometric_of_norm_lt_one hu
