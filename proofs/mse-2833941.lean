import OMAStatements.S_mse_2833941
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2833941.main := by
  refine ⟨fun x => ?_, fun p hp hper => ?_⟩
  · show (x + 1) - (⌊x + 1⌋ : ℝ) = x - ⌊x⌋
    rw [Int.floor_add_one]
    push_cast
    ring
  · by_contra hlt
    push_neg at hlt
    have hf : ⌊p⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hp.le, hlt⟩
    have h := hper 0
    simp only [zero_add] at h
    rw [hf] at h
    simp at h
    linarith
