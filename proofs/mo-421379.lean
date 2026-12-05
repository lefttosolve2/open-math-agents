import OMAStatements.S_mo_421379
import Mathlib

/-!
Given R, the point R a y represents the profile x ↦ d (mul a x) y: both inequalities follow from the
triangle inequality, the tensor bound and the unit and counit laws. Conversely, choosing representing
points R a y gives the unit and counit from reflexivity, and nonexpansiveness from the triangle
inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by
  intro X d mul _ refl tri tensor _ _
  constructor
  · rintro ⟨R, h1, h2, h3⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · calc d (mul a x) y ≤ d (mul a x) (mul a (R a y)) + d (mul a (R a y)) y := tri _ _ _
        _ = d (mul a x) (mul a (R a y)) := by rw [h3 a y, add_zero]
        _ ≤ d a a + d x (R a y) := tensor a a x (R a y)
        _ = d x (R a y) := by rw [refl a, zero_add]
    · calc d x (R a y) ≤ d x (R a (mul a x)) + d (R a (mul a x)) (R a y) := tri _ _ _
        _ = d (R a (mul a x)) (R a y) := by rw [h2 a x, zero_add]
        _ ≤ d (mul a x) y := h1 a (mul a x) y
  · intro h
    choose R hR using h
    have hc : ∀ a y, d (mul a (R a y)) y = 0 := fun a y => (hR a y (R a y)).trans (refl _)
    refine ⟨R, fun a y z => ?_, fun a x => (hR a (mul a x) x).symm.trans (refl _), hc⟩
    calc d (R a y) (R a z) = d (mul a (R a y)) z := (hR a z (R a y)).symm
      _ ≤ d (mul a (R a y)) y + d y z := tri _ _ _
      _ = d y z := by rw [hc a y, zero_add]
