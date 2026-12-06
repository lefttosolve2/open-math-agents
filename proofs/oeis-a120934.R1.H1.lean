import OMAReductions.R_oeis_a120934_R1
import Mathlib

theorem fl (p L : ℕ) (hp : 0 < p) (h1 : Real.exp 1 ^ L ≤ p) (h2 : (p : ℝ) < Real.exp 1 ^ (L + 1)) :
    Nat.floor (Real.log (p : ℝ)) = L := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hexp : ∀ n : ℕ, Real.exp (n : ℝ) = Real.exp 1 ^ n := by
    intro n; rw [← Real.exp_nat_mul]; simp
  rw [Nat.floor_eq_iff (Real.log_nonneg (by exact_mod_cast hp))]
  constructor
  · exact (Real.le_log_iff_exp_le hp').2 (by rw [hexp]; exact h1)
  · refine (Real.log_lt_iff_lt_exp hp').2 ?_
    have := hexp (L + 1)
    push_cast at this
    rw [this]; exact h2

theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  have x0 : (0:ℝ) < Real.exp 1 := Real.exp_pos 1
  intro n h1 h3
  interval_cases n
  · refine ⟨2, by norm_num, ?_⟩
    have : Nat.floor (Real.log ((2:ℕ) : ℝ)) = 0 := by
      apply fl 2 0 (by norm_num)
      · simp
      · norm_num; linarith
    unfold OMA.S_oeis_a120934.primesInLogInterval
    rw [this]; decide +kernel
  · refine ⟨11, by norm_num, ?_⟩
    have : Nat.floor (Real.log ((11:ℕ) : ℝ)) = 2 := by
      apply fl 11 2 (by norm_num)
      · have : Real.exp 1 ^ 2 < (2.7182818286:ℝ) ^ 2 := pow_lt_pow_left₀ e2 x0.le (by norm_num)
        norm_num at this ⊢; linarith
      · have : (2.7182818283:ℝ) ^ 3 < Real.exp 1 ^ 3 := pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
        norm_num at this ⊢; linarith
    unfold OMA.S_oeis_a120934.primesInLogInterval
    rw [this]; decide +kernel
  · refine ⟨457, by norm_num, ?_⟩
    have : Nat.floor (Real.log ((457:ℕ) : ℝ)) = 6 := by
      apply fl 457 6 (by norm_num)
      · have : Real.exp 1 ^ 6 < (2.7182818286:ℝ) ^ 6 := pow_lt_pow_left₀ e2 x0.le (by norm_num)
        norm_num at this ⊢; linarith
      · have : (2.7182818283:ℝ) ^ 7 < Real.exp 1 ^ 7 := pow_lt_pow_left₀ e1 (by norm_num) (by norm_num)
        norm_num at this ⊢; linarith
    unfold OMA.S_oeis_a120934.primesInLogInterval
    rw [this]; decide +kernel
