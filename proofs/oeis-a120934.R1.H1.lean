import OMAReductions.R_oeis_a120934_R1
import Mathlib.Tactic

-- Step oeis-a120934.R1.H1: hypothesis H1 of reduction oeis-a120934.R1
-- Credit: @ehsanmok

namespace OMA.Aoeis_a120934H1

open OMA.S_oeis_a120934

theorem floor_log_two : Nat.floor (Real.log (2 : ℝ)) = 0 := by
  have h := Real.log_two_lt_d9
  have h0 : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
  rw [Nat.floor_eq_iff h0]
  push_cast
  exact ⟨h0, by linarith⟩

theorem floor_log_eleven : Nat.floor (Real.log (11 : ℝ)) = 2 := by
  have hpos : (0 : ℝ) < 11 := by norm_num
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have ea : Real.exp 2 = Real.exp 1 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have eb : Real.exp 3 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have lo : (2 : ℝ) ≤ Real.log 11 := by
    rw [Real.le_log_iff_exp_le hpos, ea]
    have : Real.exp 1 ^ 2 ≤ (2.7182818286 : ℝ) ^ 2 := by gcongr
    nlinarith
  have hi : Real.log 11 < 3 := by
    rw [Real.log_lt_iff_lt_exp hpos, eb]
    have : (2.7182818283 : ℝ) ^ 3 ≤ Real.exp 1 ^ 3 := by gcongr
    nlinarith
  rw [Nat.floor_eq_iff (by linarith)]
  push_cast
  exact ⟨lo, by linarith⟩

theorem floor_log_641 : Nat.floor (Real.log (641 : ℝ)) = 6 := by
  have hpos : (0 : ℝ) < 641 := by norm_num
  have h1 := Real.exp_one_lt_d9
  have h2 := Real.exp_one_gt_d9
  have he0 : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have ea : Real.exp 6 = Real.exp 1 ^ 6 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have eb : Real.exp 7 = Real.exp 1 ^ 7 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have lo : (6 : ℝ) ≤ Real.log 641 := by
    rw [Real.le_log_iff_exp_le hpos, ea]
    have : Real.exp 1 ^ 6 ≤ (2.7182818286 : ℝ) ^ 6 := by gcongr
    nlinarith
  have hi : Real.log 641 < 7 := by
    rw [Real.log_lt_iff_lt_exp hpos, eb]
    have : (2.7182818283 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := by gcongr
    nlinarith
  rw [Nat.floor_eq_iff (by linarith)]
  push_cast
  exact ⟨lo, by linarith⟩

theorem count_two : primesInLogInterval 2 = 1 := by
  unfold primesInLogInterval
  rw [show (((2 : ℕ)) : ℝ) = (2 : ℝ) by norm_num, floor_log_two]
  decide +kernel

theorem count_eleven : primesInLogInterval 11 = 2 := by
  unfold primesInLogInterval
  rw [show (((11 : ℕ)) : ℝ) = (11 : ℝ) by norm_num, floor_log_eleven]
  decide +kernel

theorem count_641 : primesInLogInterval 641 = 3 := by
  unfold primesInLogInterval
  rw [show (((641 : ℕ)) : ℝ) = (641 : ℝ) by norm_num, floor_log_641]
  decide +kernel

end OMA.Aoeis_a120934H1

theorem OMA.solution : OMA.R_oeis_a120934_R1.H1 := by
  intro n h1 h3
  interval_cases n
  · exact ⟨2, by norm_num, OMA.Aoeis_a120934H1.count_two⟩
  · exact ⟨11, by norm_num, OMA.Aoeis_a120934H1.count_eleven⟩
  · exact ⟨641, by norm_num, OMA.Aoeis_a120934H1.count_641⟩
