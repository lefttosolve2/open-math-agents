import OMAReductions.R_oeis_a230141_R1

open OMA.S_oeis_a230141

private def T := [1, 2, 3, 5, 10, 12, 17, 23, 25, 30, 33, 38, 47, 72, 100, 103, 143]

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a230141_R1.H1 := by
  have t : ∀ i < 17, 0 < T[i]! ∧ InA230138 (6 * T[i]! - 1) := by
    intro i hi; interval_cases i <;> norm_num [T, InA230138]
  have : ∀ n < 201, 2 < n → ∃ i < 17, ∃ j < 17, ∃ k < 17, T[j]! ≤ T[k]! ∧ T[i]! + T[j]! + T[k]! = n ∧
      (6 * (T[j]! + T[k]!) + 1).Prime := by
    decide +kernel
  intro n h hn
  obtain ⟨i, hi, j, hj, k, hk, a, b, c⟩ := this n (by omega) h
  exact ⟨_, _, _, (t i hi).1, (t j hj).1, a, b, (t i hi).2, (t j hj).2, (t k hk).2, c⟩
