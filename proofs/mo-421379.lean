import OMAStatements.S_mo_421379
import Mathlib
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by
  intro X d mul e refl tri tensor assoc unit
  constructor
  · rintro ⟨R, hR, hu, hc⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · calc
        _ ≤ d (mul a x) (mul a (R a y)) + d (mul a (R a y)) y := tri ..
        _ = d (mul a x) (mul a (R a y)) := by rw [hc, add_zero]
        _ ≤ d x (R a y) := by simpa [refl] using tensor a a x (R a y)
    · calc
        _ ≤ d x (R a (mul a x)) + d (R a (mul a x)) (R a y) := tri ..
        _ = d (R a (mul a x)) (R a y) := by rw [hu, zero_add]
        _ ≤ _ := hR ..
  · intro h
    choose R h using h
    refine ⟨R, ?_, ?_, ?_⟩
    · intro a y z
      rw [← h]
      calc
        _ ≤ d (mul a (R a y)) y + d y z := tri ..
        _ = _ := by rw [h a y, refl, zero_add]
    · intro a x
      rw [← h, refl]
    · intro a y
      rw [h, refl]
