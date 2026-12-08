import OMAStatements.S_mse_615141
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_615141.main := by
  refine summable_of_ratio_norm_eventually_le (r := 3 / 4) (by norm_num) (Filter.Eventually.of_forall (fun n => ?_))
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hF : (0 : ℝ) < ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have e1 : ((2 * (n + 1)).factorial : ℝ) = ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * ((2 * n).factorial : ℝ) := by
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have e2 : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hs : 0 < Real.sqrt ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := Real.sqrt_pos.mpr (by positivity)
  have ht : 0 < Real.sqrt ((2 * n).factorial : ℝ) := Real.sqrt_pos.mpr hF
  have ht' := ht.ne'
  have h4 : 4 * ((n : ℝ) + 1) ≤ 3 * Real.sqrt ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by
    have h := Real.sqrt_le_sqrt (show (4 * ((n : ℝ) + 1) / 3) ^ 2 ≤ (2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1) by nlinarith)
    rw [Real.sqrt_sq (by positivity)] at h
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), e1, e2,
    Real.sqrt_mul (by positivity)]
  rw [div_le_iff₀ (mul_pos hs ht)]
  have e3 : 3 / 4 * ((n.factorial : ℝ) / Real.sqrt ((2 * n).factorial : ℝ)) *
      (Real.sqrt ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) * Real.sqrt ((2 * n).factorial : ℝ)) =
      3 / 4 * (n.factorial : ℝ) * Real.sqrt ((2 * (n : ℝ) + 2) * (2 * (n : ℝ) + 1)) := by
    first
    | (field_simp; done)
    | (field_simp; ring)
  rw [e3]
  nlinarith [mul_le_mul_of_nonneg_left h4 hf.le]
