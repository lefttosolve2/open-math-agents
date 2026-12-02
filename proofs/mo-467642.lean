import OMAStatements.S_mo_467642
import Mathlib

/-! Direct computation: `1/4 + 1/6 + 1/8 + 1/9 + 1/10 + 1/12 + 1/15 + 1/18 + 1/24 = 1`, and each
denominator is composite. -/

theorem OMA.solution : type_of% @OMA.S_mo_467642.main := by
  refine ⟨?_, ?_⟩
  · simp [Finset.sum_insert]
    norm_num
  · intro c hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
