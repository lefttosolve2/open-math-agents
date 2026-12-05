import OMAReductions.R_oeis_a166051_R1

-- Step oeis-a166051.R1.H1: hypothesis H1 of reduction oeis-a166051.R1
-- Credit: @Whiteoak789
-- H1 := ∀ k : ℕ, 165 < k → k % 4 = 1 → ¬ IsSquare k → (k % 8 = 1 ∨ ¬ Squarefree k) →     ∃ u : ℕ, 1 ≤ u ∧ u ≤ (k - 1) / 2 ∧ ∑ i ∈ Finset.Icc 1 u, jacobiSym (i : ℤ) k < 0

-- Method: the reduction file itself already proves this hypothesis as `H1_verified`.

theorem OMA.solution : OMA.R_oeis_a166051_R1.H1 :=
  OMA.R_oeis_a166051_R1.H1_verified

