import OMAStatements.S_mo_293064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k hk heven
  obtain ⟨j, hj⟩ := heven
  have hj1 : 1 ≤ j := by omega
  have hk1 : k - 1 = (k - 2) + 1 := by omega
  have hP : (2 : ℤ) ^ (k - 1) = 2 * (2 : ℤ) ^ (k - 2) := by
    rw [hk1, pow_succ']
  have hPr : (2 : ℝ) ^ (k - 1) = 2 * (((2 : ℤ) ^ (k - 2) : ℤ) : ℝ) := by
    push_cast
    rw [hk1, pow_succ']
  have hkz : (k : ℤ) = 2 * (j : ℤ) := by
    rw [hj]
    push_cast
    ring
  have hkr : (k : ℝ) = 2 * (j : ℝ) := by
    rw [hj]
    push_cast
    ring
  set Q : ℤ := (2 : ℤ) ^ (k - 2) with hQ
  have hint : (((2 : ℤ) ^ (k - 1) + 1) * ((k : ℤ) - 1) - 1) / 2 = 2 * Q * j - Q + j - 1 := by
    rw [hP, hkz]
    have e1 : (2 * Q + 1) * (2 * (j : ℤ) - 1) - 1 = 2 * (2 * Q * j - Q + j - 1) := by ring
    rw [e1, Int.mul_ediv_cancel_left _ (by norm_num)]
  refine ⟨?_, ?_, ?_⟩
  · apply Int.floor_mono
    have hv : (0 : ℝ) < (2 : ℝ) ^ (k - 1) + 1 := by positivity
    have hlog : (k : ℝ) - 1 ≤ Real.logb 2 ((2 : ℝ) ^ (k - 1) + 1) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hv]
      have e : ((k : ℝ) - 1) = ((k - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub (by omega)]
        simp
      rw [e, Real.rpow_natCast]
      linarith
    gcongr
  · rw [hint, Int.floor_eq_iff]
    have hx : ((2 : ℝ) ^ (k - 1) + 1) * ((k : ℝ) - 1) / 2 =
        (((2 * Q * j - Q + j - 1 : ℤ)) : ℝ) + 1 / 2 := by
      rw [hPr, hkr]
      push_cast
      ring
    rw [hx]
    constructor <;> linarith
  · rw [hint, hkz]
    have e2 : 2 * (j : ℤ) - 2 = 2 * ((j : ℤ) - 1) := by ring
    rw [e2, Int.mul_ediv_cancel_left _ (by norm_num)]
    ring
