import OMAStatements.S_mo_81250
import Mathlib

/-!
The clipped value lies in [0,1]. For the inequality, compare termwise: in each coordinate,
split on whether a i is below 0, inside [0,1], or above 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  refine ⟨fun i => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  intro f hf
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  obtain ⟨h0, h1⟩ := hf i
  rcases le_total (a i) 0 with ha | ha
  · rw [max_eq_left ha, min_eq_right zero_le_one]
    nlinarith
  · rcases le_total (a i) 1 with hb | hb
    · rw [max_eq_right ha, min_eq_right hb, sub_self]
      nlinarith [sq_nonneg (f i - a i)]
    · rw [max_eq_right ha, min_eq_left hb]
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hb),
        mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]
