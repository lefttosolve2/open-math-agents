import OMAStatements.S_mse_2593902
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2593902.main := by
  refine ⟨?_, ?_⟩
  · intro f hf h2
    have a := hf 1
    have b := hf 2
    have c := hf 3
    have d := hf 4
    norm_num at a b c d
    linarith
  · refine ⟨fun x => (⌊x⌋ : ℝ) / 2, ?_, ?_, ?_⟩
    · intro x
      show (⌊x + 1⌋ : ℝ) / 2 = (⌊x⌋ : ℝ) / 2 + (⌊(1 : ℝ)⌋ : ℝ) / 2
      rw [Int.floor_add_one, Int.floor_one]
      push_cast
      ring
    · show (⌊(2 : ℝ)⌋ : ℝ) / 2 = 1
      first | norm_num | simp
    · intro h
      have := h (1 / 2)
      have hf : ⌊(1 / 2 : ℝ)⌋ = 0 := by
        rw [Int.floor_eq_zero_iff]
        constructor <;> norm_num
      simp only [hf, Int.cast_zero] at this
      norm_num at this
