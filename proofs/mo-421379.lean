import OMAStatements.S_mo_421379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by
  intro X d mul e refl tri tensor assoc unit
  constructor
  · rintro ⟨R, hR, hu, hc⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · calc d (mul a x) y ≤ d (mul a x) (mul a (R a y)) + d (mul a (R a y)) y := tri _ _ _
        _ ≤ (d a a + d x (R a y)) + 0 := add_le_add (tensor _ _ _ _) (hc a y).le
        _ = d x (R a y) := by rw [refl, zero_add, add_zero]
    · calc d x (R a y) ≤ d x (R a (mul a x)) + d (R a (mul a x)) (R a y) := tri _ _ _
        _ ≤ 0 + d (mul a x) y := add_le_add (hu a x).le (hR a _ _)
        _ = d (mul a x) y := zero_add _
  · intro h
    choose R hR using h
    refine ⟨R, fun a y z => ?_, fun a x => ?_, fun a y => ?_⟩
    · have h1 : d (mul a (R a y)) y = 0 := by rw [hR a y (R a y), refl]
      calc d (R a y) (R a z) = d (mul a (R a y)) z := (hR a z (R a y)).symm
        _ ≤ d (mul a (R a y)) y + d y z := tri _ _ _
        _ = d y z := by rw [h1, zero_add]
    · rw [← hR a (mul a x) x, refl]
    · rw [hR a y (R a y), refl]
