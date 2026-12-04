import OMAStatements.S_mo_81250
import Mathlib

/- Coordinatewise, clamping to `[0, 1]` is the nearest point of `[0, 1]`. -/
theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  have key : ∀ t s : ℝ, 0 ≤ s → s ≤ 1 → (min 1 (max 0 t) - t) ^ 2 ≤ (s - t) ^ 2 := by
    intro t s hs0 hs1
    rcases le_total t 0 with h | h
    · rw [max_eq_left h, min_eq_right (by norm_num)]
      nlinarith [mul_nonneg hs0 (by linarith : (0 : ℝ) ≤ s - 2 * t)]
    · rw [max_eq_right h]
      rcases le_total t 1 with h' | h'
      · rw [min_eq_right h']
        nlinarith [sq_nonneg (s - t)]
      · rw [min_eq_left h']
        nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - s) (by linarith : (0 : ℝ) ≤ 2 * t - 1 - s)]
  refine ⟨fun i => ⟨?_, ?_⟩, fun f hf => ?_⟩
  · exact le_min (by norm_num) (le_max_left _ _)
  · exact min_le_left _ _
  · apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (key (a i) (f i) (hf i).1 (hf i).2) (hw i)
