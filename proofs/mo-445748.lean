import OMAStatements.S_mo_445748
import Mathlib

/-!
Since x = y + y and x ≠ 0, y + y ≠ 0. Also y + y + y + y = x + x = 0. Finally y = 0 would
give x = 0 + 0 = 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A _ x y ht hdiv hne
  refine ⟨fun h => hne (hdiv.trans h), ?_, ?_⟩
  · rw [show y + y + y + y = (y + y) + (y + y) by abel, ← hdiv, ht]
  · rintro rfl
    exact hne (by rw [hdiv, add_zero])
