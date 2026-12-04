import OMAStatements.S_mo_379086

theorem OMA.solution : type_of% @OMA.S_mo_379086.main := by
  intro n k hn hk hd
  have hs : ∀ m : ℕ, (∑ i ∈ Finset.range (m+1), (i : ℝ)) = (m : ℝ)*((m : ℝ)+1)/2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      rw [ih]
      push_cast
      ring
  rw [hs n, hs k] at hd ⊢
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_nonneg (show (0 : ℝ) ≤ n by positivity) (show (0 : ℝ) ≤ (n : ℝ)-3 by linarith)]