import OMAStatements.S_mo_360638
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360638.main := by
  intro a x ha ha1
  have hstep : ∀ y : ℝ, |OMA.S_mo_360638.step a y| ≤ a * |y| := by
    intro y
    unfold OMA.S_mo_360638.step
    split_ifs with h
    · rw [abs_zero]
      exact mul_nonneg ha.le (abs_nonneg y)
    · rw [abs_mul, abs_of_pos ha]
  have hbound : ∀ n, |OMA.S_mo_360638.orbit a x n| ≤ a ^ n * |x| := by
    intro n
    induction n with
    | zero =>
      have h0 : OMA.S_mo_360638.orbit a x 0 = x := rfl
      rw [h0, pow_zero, one_mul]
    | succ k ih =>
      have hk : OMA.S_mo_360638.orbit a x (k + 1)
          = OMA.S_mo_360638.step a (OMA.S_mo_360638.orbit a x k) := rfl
      rw [hk]
      calc |OMA.S_mo_360638.step a (OMA.S_mo_360638.orbit a x k)|
          ≤ a * |OMA.S_mo_360638.orbit a x k| := hstep _
        _ ≤ a * (a ^ k * |x|) := mul_le_mul_of_nonneg_left ih ha.le
        _ = a ^ (k + 1) * |x| := by ring
  refine ⟨hbound, ?_⟩
  have hpow : Filter.Tendsto (fun n : ℕ => a ^ n * |x|) Filter.atTop (nhds 0) := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one ha.le ha1).mul_const |x|
    rw [zero_mul] at h1
    exact h1
  refine squeeze_zero_norm (fun n => ?_) hpow
  rw [Real.norm_eq_abs]
  exact hbound n
