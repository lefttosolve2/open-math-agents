import OMAStatements.S_mse_120444
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_120444.main := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ico]
  rw [show x + 2 = x + ((2 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
  constructor
  · intro h
    have h5 : ⌊x⌋ = 5 := by omega
    rw [Int.floor_eq_iff] at h5
    norm_num at h5
    exact ⟨by linarith [h5.1], by linarith [h5.2]⟩
  · rintro ⟨h1, h2⟩
    have h5 : ⌊x⌋ = 5 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [h5]
    norm_num
