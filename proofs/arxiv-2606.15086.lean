import OMAStatements.S_arxiv_2606_15086

open OMA.S_arxiv_2606_15086

theorem OMA.solution : type_of% @OMA.S_arxiv_2606_15086.main := by
  intro l ε N B Sup Tax Leak hl hl1 hB hledger he
  have hsum : ∀ n ≤ N, l * ε * (n : ℝ) - B 0 + B n ≤
      (∑ k ∈ Finset.range n, Leak k) +
      ∑ k ∈ Finset.range n, max (Sup k - Tax k) 0 := by
    intro n
    induction n with
    | zero =>
      intro hn
      simp
    | succ n ih =>
      intro hn
      have hlt : n < N := by omega
      have hp := ih (by omega)
      have hq := hledger n hlt
      have hr := mul_le_mul_of_nonneg_left (he n hlt) hl.le
      have hs : Sup n - Tax n ≤ max (Sup n - Tax n) 0 := le_max_left _ _
      push_cast
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      linarith
  have h := hsum N le_rfl
  have hn := hB N
  linarith
