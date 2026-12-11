import OMAReductions.R_oeis_a304331_R1

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a304331_R1.H1 := by
  intro n a b
  obtain ⟨k, -, c, d, e⟩ := (by decide +kernel : ∀ n < 301, 1 < n → ∃ k < 14, 1 < k ∧ Nat.fib k < n ∧
    Squarefree (n - Nat.fib k)) n (by omega) b
  exact ⟨k, _, c, by omega, e, by omega⟩
