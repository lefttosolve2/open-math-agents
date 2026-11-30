import OMAStatements.S_mo_115751
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_115751.main := by
  intro n d m A b F a ha
  refine ⟨by omega, ?_⟩
  intro x _
  refine ⟨fun i => le_max_right _ _, ?_, ?_⟩
  · apply Finset.sum_congr rfl
    intro i _
    congr 2
    show F x i + max (-F x i) 0 = max (F x i) 0
    rcases le_total (F x i) 0 with h | h
    · rw [max_eq_left (by linarith : (0:ℝ) ≤ -F x i), max_eq_right h]
      ring
    · rw [max_eq_right (by linarith : -F x i ≤ 0), max_eq_left h]
      ring
  · intro s hs
    apply Finset.sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (ha i).le
    have hsi : 0 ≤ s i := hs i
    rcases le_total (F x i) 0 with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg (F x i + s i)]
    · rw [max_eq_left h]
      nlinarith
