import OMAReductions.R_oeis_a005563_R1

-- Step oeis-a005563.R1.H1: hypothesis H1 of reduction oeis-a005563.R1
-- For k at most 7, k! is at most 5040, so n is below 72; check every case.

theorem OMA.solution : OMA.R_oeis_a005563_R1.H1 := by
  show ∀ n k : ℕ, k ≤ 7 → n ^ 2 = k.factorial + 1 →
    n = 5 ∧ k = 4 ∨ n = 11 ∧ k = 5 ∨ n = 71 ∧ k = 7
  intro n k hk h
  have hf : k.factorial ≤ 5040 := by
    calc k.factorial ≤ (7).factorial := Nat.factorial_le hk
      _ = 5040 := by decide
  have hn : n < 72 := by
    by_contra hc
    push Not at hc
    nlinarith
  clear hf
  interval_cases k <;> norm_num [Nat.factorial] at h ⊢ <;> interval_cases n <;> omega
