import OMAReductions.R_SierpinskiNumber_extended_sierpinski_problem_R2_H4_R1

-- Step SierpinskiNumber.extended_sierpinski_problem.R2.H4.R1.H2: hypothesis H2 of reduction SierpinskiNumber.extended_sierpinski_problem.R2.H4.R1
-- Credit: @markgoho
-- H2 := ∀ c ∈ ([(91549, 24, 6), (131179, 36, 2), (163187, 24, 15), (200749, 24, 18),       (209611, 24, 8), (227723, 24, 13), (229673, 36, 33), (238411, 12, 0)] : List (ℕ × ℕ × ℕ)),     (∃ n : ℕ, (c.1 * 2 ^ n + 1).Prime) ↔     ∃ t : ℕ, let n := c.2.1 * (128 + t) + c.2.2              let N := c.1 * 2 ^ n + 1              (fun x : ℕ => x ^ 2 % N)^[n - 1] (3 ^ c.1 % N) = N - 1

theorem OMA.solution : OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2_H4_R1.H2 := by
  intro c hc
  exact OMA.R_SierpinskiNumber_extended_sierpinski_problem_R2.candidate_search_iff c hc

