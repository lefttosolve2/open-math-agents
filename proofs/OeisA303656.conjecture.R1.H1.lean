import OMAReductions.R_OeisA303656_conjecture_R1

-- Step OeisA303656.conjecture.R1.H1: hypothesis H1 of reduction OeisA303656.conjecture.R1
-- Credit: @dogaozden (first proof); shorter proof: one bounded search, decided by the kernel,
-- finds a, b < 23, c < 6, d < 4 for every n in 2..500.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_OeisA303656_conjecture_R1.H1 := by
  intro n h0 hN
  obtain ⟨a, -, b, -, c, -, d, -, h⟩ := (by decide +kernel : ∀ n < 501, 1 < n →
    ∃ a < 23, ∃ b < 23, ∃ c < 6, ∃ d < 4, n = a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d) n (by omega) h0
  exact ⟨a, b, c, d, h⟩
