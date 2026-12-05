import OMAStatements.S_arxiv_1909_00459
import Mathlib

open OMA.S_arxiv_1909_00459

namespace OMA.P_arxiv_1909_00459

/-- At p = 4 the claimed constant is too small: 4 + 4 L^4 < 1 + (L + 1)^4 for L = log 2. -/
lemma key_ineq : 4 + 4 * Real.log 2 ^ 4 < 1 + (Real.log 2 + 1) ^ 4 := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  set L := Real.log 2
  have hL0 : 0 < L := by linarith
  have hL3 : 0 < L ^ 3 := pow_pos hL0 3
  have hL2' : 0 < L ^ 2 := pow_pos hL0 2
  have h43 : L ^ 4 < L ^ 3 := by
    have := mul_lt_mul_of_pos_left (show L < 1 by linarith) hL3
    nlinarith
  nlinarith

end OMA.P_arxiv_1909_00459

/-- Counterexample: p = 4 and x = y = e. Then f_4(2e) = (1 + (1 + log 2)^4) 2e, while the claimed
bound is 2 (1 + (log 2)^4) (2e + 2e) = 8e (1 + (log 2)^4), which is smaller. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1909_00459.main) := by
  intro h
  have e0 : 0 < Real.exp 1 := Real.exp_pos 1
  have H := h 4 (by norm_num) (Real.exp 1) (Real.exp 1) e0.le e0.le
  have hL1 := Real.log_two_gt_d9
  have hlog : Real.log (Real.exp 1 + Real.exp 1) = Real.log 2 + 1 := by
    rw [show Real.exp 1 + Real.exp 1 = 2 * Real.exp 1 by ring, Real.log_mul (by norm_num) e0.ne',
      Real.log_exp]
  have hp1 : Real.posLog (Real.exp 1 + Real.exp 1) = Real.log 2 + 1 := by
    rw [Real.posLog, hlog]; apply max_eq_right; linarith
  have hp2 : Real.posLog (Real.exp 1) = 1 := by
    rw [Real.posLog, Real.log_exp]; norm_num
  have r4 : ∀ t : ℝ, t ^ (4:ℝ) = t ^ (4:ℕ) := fun t => by
    rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  simp only [f, hp1, hp2, r4] at H
  nlinarith [mul_lt_mul_of_pos_right OMA.P_arxiv_1909_00459.key_ineq e0]
