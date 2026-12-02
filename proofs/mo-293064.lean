import OMAStatements.S_mo_293064
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293064.main := by
  intro k hk hev
  obtain ⟨r, hr⟩ := hev
  obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+2 := ⟨r-1, by omega⟩
  have h1 : 2*j+2-1 = 2*j+1 := by omega
  have h2 : 2*j+2-2 = 2*j := by omega
  rw [h1, h2]
  have key : ⌊((2:ℝ)^(2*j+1)+1) * (((2*j+2 : ℕ) : ℝ) - 1)/2⌋ = (2*j+1) * 2^(2*j) + j := by
    rw [Int.floor_eq_iff]
    have : ((2:ℝ)^(2*j+1)+1) * (((2*j+2 : ℕ) : ℝ) - 1)/2 = (((2*j+1) * 2^(2*j) + j : ℤ) : ℝ) + 1/2 := by
      push_cast; ring
    rw [this]; constructor <;> linarith
  have hnum : ((2:ℤ)^(2*j+1)+1) * (((2*j+2 : ℕ) : ℤ) - 1) - 1 = 2 * ((2*j+1) * 2^(2*j) + j) := by
    push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [key]
    apply Int.le_floor.mpr
    rw [← key]
    refine le_trans (Int.floor_le _) ?_
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity)]
    have : ((2*j+2 : ℕ) : ℝ) - 1 = ((2*j+1 : ℕ) : ℝ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
    linarith
  · rw [key, hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
  · rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num)]
    have : ((2*j+2 : ℕ) : ℤ) - 2 = 2 * (j:ℤ) := by push_cast; ring
    rw [this, Int.mul_ediv_cancel_left _ (by norm_num)]
    push_cast; ring

