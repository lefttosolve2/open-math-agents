import OMAStatements.S_mse_11122
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_11122.main := by
  intro a b p hp hab
  have h2 : (0 : ℝ) < 2 ^ p := Real.rpow_pos_of_pos (by norm_num) p
  have helper : ∀ x y : ℝ, 0 ≤ x → x ≤ y → 0 < y → (x + y) ^ p < 2 ^ p * (x ^ p + y ^ p) := by
    intro x y hx hxy hy
    have hyp : 0 < y ^ p := Real.rpow_pos_of_pos hy p
    by_cases hx0 : x = 0
    · subst hx0
      have h21 : (1 : ℝ) < 2 ^ p := Real.one_lt_rpow (by norm_num) hp
      rw [zero_add, Real.zero_rpow hp.ne', zero_add]
      nlinarith
    · have hxp : 0 < x ^ p := Real.rpow_pos_of_pos (lt_of_le_of_ne hx (Ne.symm hx0)) p
      calc (x + y) ^ p ≤ (2 * y) ^ p := Real.rpow_le_rpow (by linarith) (by linarith) hp.le
        _ = 2 ^ p * y ^ p := Real.mul_rpow (by norm_num) hy.le
        _ < 2 ^ p * (x ^ p + y ^ p) := by nlinarith
  have hs : |a + b| ^ p ≤ (|a| + |b|) ^ p := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le a b) hp.le
  rcases le_total |a| |b| with h | h
  · have hb : 0 < |b| := by
      rcases hab with ha | hb
      · exact lt_of_lt_of_le (abs_pos.mpr ha) h
      · exact abs_pos.mpr hb
    have := helper |a| |b| (abs_nonneg a) h hb
    linarith
  · have ha : 0 < |a| := by
      rcases hab with ha | hb
      · exact abs_pos.mpr ha
      · exact lt_of_lt_of_le (abs_pos.mpr hb) h
    have := helper |b| |a| (abs_nonneg b) h ha
    rw [add_comm |b| |a|, add_comm (|b| ^ p)] at this
    linarith
