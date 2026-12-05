import OMAReductions.R_oeis_a089381_R1

-- Step oeis-a089381.R1.H1: hypothesis H1 of reduction oeis-a089381.R1
-- Credit: @markgoho
-- H1 := ∀ k : ℕ, 1 ≤ k → k ≤ 30 → ∃ i p : ℕ, 0 < p ∧ P^[i + p] k = P^[i] k

theorem OMA.solution : OMA.R_oeis_a089381_R1.H1 := by
  intro k h1 h2
  refine ⟨3, 2, by norm_num, ?_⟩
  interval_cases k <;>
    norm_num [Function.iterate_succ, OMA.S_oeis_a089381.P, OMA.S_oeis_a089381.rev, Nat.ofDigits]
