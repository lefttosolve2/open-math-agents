import OMAReductions.R_oeis_a304331_R1

-- Step oeis-a304331.R1.H1: hypothesis H1 of reduction oeis-a304331.R1
-- Bounded search: for each n from 2 to 300 some k in [2, 6] has fib k < n and n - fib k squarefree.

theorem OMA.solution : OMA.R_oeis_a304331_R1.H1 := by
  have h : ∀ n, n ≤ 300 → 1 < n → ∃ k, k ≤ 6 ∧ 1 < k ∧ k.fib < n ∧ Squarefree (n - k.fib) := by
    decide +kernel
  intro n hn h1
  obtain ⟨k, -, hk, h2, h3⟩ := h n hn h1
  exact ⟨k, _, hk, by omega, h3, by omega⟩
