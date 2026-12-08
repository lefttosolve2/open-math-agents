import OMAStatements.S_mse_268639
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_268639.main := by
  intro hs
  have key : ∀ n : ℕ, 1 / (2 * (n : ℝ)) ≤ (1 / (n : ℝ)) ^ (1 + 1 / (n : ℝ)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      have h2n : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.le_of_lt n.lt_two_pow_self)
      have hr : (n : ℝ) ^ (1 / (n : ℝ)) ≤ 2 := by
        calc (n : ℝ) ^ (1 / (n : ℝ)) ≤ ((2 : ℝ) ^ n) ^ (1 / (n : ℝ)) :=
              Real.rpow_le_rpow hn'.le h2n (by positivity)
          _ = 2 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), mul_one_div_cancel hn'.ne',
                Real.rpow_one]
      have hr0 : 0 < (n : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hn' _
      rw [Real.rpow_add (one_div_pos.mpr hn'), Real.rpow_one, Real.div_rpow zero_le_one hn'.le, Real.one_rpow]
      rw [div_mul_div_comm, one_mul, one_div_le_one_div (by linarith) (mul_pos hn' hr0)]
      nlinarith [mul_le_mul_of_nonneg_left hr hn'.le]
  have h2 : Summable (fun n : ℕ => 1 / (2 * (n : ℝ))) :=
    Summable.of_nonneg_of_le (fun n => by positivity) key hs
  have h3 : Summable (fun n : ℕ => 1 / (n : ℝ)) := by
    refine (h2.mul_left 2).congr (fun n => ?_)
    ring
  exact Real.not_summable_one_div_natCast h3
