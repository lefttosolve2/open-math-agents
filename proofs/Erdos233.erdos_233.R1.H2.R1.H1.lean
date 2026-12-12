import OMAReductions.R_Erdos233_erdos_233_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos233_erdos_233_R1_H2_R1.H1 := by
  intro s g k M _ hm
  -- At depth m the layers pay for the square up to the next threshold.
  have layer (x m : ℕ) :
      min x ((m + 1) * k) ^ 2 ≤ k ^ 2 + 3 * k ^ 2 *
        ∑ j ∈ range m, if (j + 1) * k ≤ x then j + 1 else 0 := by
    induction m with
    | zero =>
      simpa using Nat.pow_le_pow_left (min_le_right x k) 2
    | succ m ih =>
      rw [sum_range_succ, mul_add, ← add_assoc]
      by_cases h : (m + 1) * k ≤ x
      · rw [if_pos h]
        rw [min_eq_right h] at ih
        refine le_trans (Nat.pow_le_pow_left (min_le_right x _) 2) ?_
        refine le_trans ?_ (Nat.add_le_add_right ih _)
        nlinarith [Nat.zero_le (m * k ^ 2)]
      · rw [if_neg h, mul_zero, add_zero]
        rw [min_eq_left (le_of_not_ge h)] at ih
        exact (Nat.pow_le_pow_left (min_le_left _ _) 2).trans ih
  calc
    _ ≤ ∑ n ∈ s, (k ^ 2 + 3 * k ^ 2 *
        ∑ j ∈ range M, if (j + 1) * k ≤ g n then j + 1 else 0) := by
      refine sum_le_sum fun n hn => ?_
      have h := layer (g n) M
      rw [min_eq_left ((hm n hn).trans (Nat.mul_le_mul_right k (Nat.le_succ M)))] at h
      exact h
    _ = _ := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, sum_comm]
      simp only [← sum_filter, sum_const, smul_eq_mul, mul_comm]
