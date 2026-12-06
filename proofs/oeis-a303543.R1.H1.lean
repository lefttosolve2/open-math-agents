import OMAReductions.R_oeis_a303543_R1

-- Step oeis-a303543.R1.H1: hypothesis H1 of reduction oeis-a303543.R1
-- A bounded search over a, b, k, m (with Catalan numbers evaluated directly) is checked by the kernel.

theorem OMA.solution : OMA.R_oeis_a303543_R1.H1 := fun n h g =>
  let ⟨k, _, p, a, _, m, _, q, b, _, e⟩ := (by decide +kernel : ∀ n ≤ 300, 1 < n → ∃ k ≤ 6, 0 < k ∧ ∃ a ≤ 17, ∃ m ≤ 6, 0 < m ∧ ∃ b ≤ 17, a ^ 2 + b ^ 2 + catalan k + catalan m = n) n h g
  ⟨a, b, k, m, p, q, e⟩
