import OMAReductions.R_oeis_a234808_R1

-- Step oeis-a234808.R1.H2: hypothesis H2 of reduction oeis-a234808.R1
-- Credit: @sdphadke
-- H2 := ∀ n : ℕ, (n = 1 ∨ n = 8) →
--     (0 < n ∧ ¬ ∃ k : ℕ, 0 < k ∧ k < n ∧ (k + Nat.totient (n - k)).Prime ∧
--       (2 * n - (k + Nat.totient (n - k))).Prime)
-- Finite check: for n = 1 the range of k is empty; for n = 8 there are seven
-- cases, each closed by kernel computation (decide +kernel). The argument
-- mirrors the reduction file's own h2_true lemma.

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a234808_R1.H2 := by
  intro n hn
  rcases hn with rfl | rfl <;>
    refine ⟨by norm_num, ?_⟩ <;>
    rintro ⟨k, hk0, hkn, ha, hb⟩ <;>
    interval_cases k <;>
    revert ha hb <;>
    decide +kernel
