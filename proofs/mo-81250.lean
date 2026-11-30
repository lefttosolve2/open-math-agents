import OMAStatements.S_mo_81250
import Mathlib

/-!
# mo-81250: the clipped value minimizes a weighted quadratic functional on `[0,1]^n`

AI-assisted (Claude). Credit @timlantin.

Source: https://mathoverflow.net/questions/81250

Proof sketch. The clipped value `min 1 (max 0 a)` lies in `[0,1]`. The sum is compared
termwise: for `f ∈ [0,1]`, `(clip a - a)^2 ≤ (f - a)^2`, by the three cases `a ≤ 0`,
`0 ≤ a ≤ 1`, `1 ≤ a`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_81250.main := by
  intro n a w hw
  refine ⟨fun i => ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩, ?_⟩
  intro f hf
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hw i)
  obtain ⟨h0, h1⟩ := hf i
  rcases le_total (a i) 0 with h | h
  · rw [max_eq_left h, min_eq_right zero_le_one]
    nlinarith [mul_nonneg h0 (neg_nonneg.2 h), sq_nonneg (f i)]
  · rw [max_eq_right h]
    rcases le_total (a i) 1 with h' | h'
    · rw [min_eq_right h']
      nlinarith [sq_nonneg (f i - a i)]
    · rw [min_eq_left h']
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h'), sq_nonneg (f i - 1)]
