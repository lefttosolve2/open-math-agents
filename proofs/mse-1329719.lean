import OMAStatements.S_mse_1329719
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1329719.main := by
  intro a b h
  have hsq := Real.goldenRatio_sq
  have key : ((2 + a + b : ℤ) : ℝ) * Real.goldenRatio = ((-a : ℤ) : ℝ) := by
    push_cast
    linear_combination h - (Real.goldenRatio + a + 1) * hsq
  by_cases hc : 2 + a + b = 0
  · have h0 : ((-a : ℤ) : ℝ) = 0 := by
      rw [← key, hc]
      simp
    have ha : a = 0 := by
      have := (Int.cast_eq_zero).mp h0
      omega
    have hb : b = -2 := by omega
    refine ⟨-1, ne_of_lt (by linarith [Real.goldenRatio_pos]), ?_⟩
    subst ha
    subst hb
    norm_num
  · exfalso
    have hirr := Real.goldenRatio_irrational.intCast_mul hc
    rw [key] at hirr
    exact Int.not_irrational (-a) hirr
