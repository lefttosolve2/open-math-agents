import OMAStatements.S_oeis_a156849

-- Adapted from @ShoQo's count argument in
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a156849.lean
-- Move the root, its rank and the closed form together by one period.
open OMA.S_oeis_a156849

theorem OMA.solution : type_of% @OMA.S_oeis_a156849.main := by
  have shift (k : ℕ) : (529 + k) ^ 2 % 529 = k ^ 2 % 529 := by
    rw [Nat.pow_mod, Nat.add_mod_left, ← Nat.pow_mod]
  have period : Nat.count (fun k => k ^ 2 % 529 = 2) 529 = 2 := by decide +kernel
  have root (m : ℕ) : ∃ k : ℕ, k ^ 2 % 529 = 2 ∧
      Nat.count (fun j => j ^ 2 % 529 = 2) k = m ∧
      (k : ℚ) = 529 * ((m + 1 : ℕ) : ℚ) / 2 - 529 / 4 - 95 * (-1) ^ (m + 1) / 4 := by
    induction m using Nat.twoStepInduction with
    | zero => exact ⟨156, by decide, by decide +kernel, by norm_num⟩
    | one => exact ⟨373, by decide, by decide +kernel, by norm_num⟩
    | more m ih _ =>
      obtain ⟨k, hk, hc, hf⟩ := ih
      refine ⟨529 + k, (shift k).trans hk, ?_, ?_⟩
      · rw [Nat.count_add, period, add_comm 2]
        simp only [shift, hc]
      · push_cast at hf ⊢
        rw [hf]
        ring
  have closed (n : ℕ) (hn : 1 ≤ n) :
      (a n : ℚ) = 529 * n / 2 - 529 / 4 - 95 * (-1) ^ n / 4 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨k, hk, hc, hf⟩ := root m
    have e := Nat.nth_count (p := fun j => j ^ 2 % 529 = 2) (n := k) hk
    rw [hc] at e
    rw [a, Nat.add_sub_cancel, show 23 ^ 2 = (529 : ℕ) by decide, e]
    exact hf
  refine ⟨fun n hn => ?_, closed⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [closed _ (by omega), closed _ (by omega), closed _ (by omega), closed _ (by omega)]
  simp only [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
    show m + 4 - 3 = m + 1 by omega]
  push_cast
  ring
