import OMAStatements.S_mo_421379
open scoped ENNReal
open OMA.S_mo_421379
namespace OMAAux_S_mo_421379

theorem main_aux : ∀ {X : Type*} (d : X → X → ℝ≥0∞) (mul : X → X → X) (e : X)
    (refl : ∀ x, d x x = 0) (tri : ∀ x y z, d x z ≤ d x y + d y z)
    (tensor : ∀ a b x y, d (mul a x) (mul b y) ≤ d a b + d x y)
    (assoc : ∀ a b c, d (mul (mul a b) c) (mul a (mul b c)) = 0 ∧ d (mul a (mul b c)) (mul (mul a b) c) = 0)
    (unit : ∀ a, (d (mul e a) a = 0 ∧ d a (mul e a) = 0) ∧ (d (mul a e) a = 0 ∧ d a (mul a e) = 0)),
    (∃ R : X → X → X, (∀ a y z, d (R a y) (R a z) ≤ d y z) ∧
      (∀ a x, d x (R a (mul a x)) = 0) ∧ (∀ a y, d (mul a (R a y)) y = 0)) ↔
    ∀ a y, ∃ r, ∀ x, d (mul a x) y = d x r  := by
  intro X d mul e refl tri tensor assoc unit
  constructor
  · rintro ⟨R, h1, h2, h3⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · calc d (mul a x) y ≤ d (mul a x) (mul a (R a y)) + d (mul a (R a y)) y := tri _ _ _
        _ ≤ (d a a + d x (R a y)) + 0 := add_le_add (tensor _ _ _ _) (h3 a y).le
        _ = d x (R a y) := by rw [refl, zero_add, add_zero]
    · calc d x (R a y) ≤ d x (R a (mul a x)) + d (R a (mul a x)) (R a y) := tri _ _ _
        _ ≤ 0 + d (mul a x) y := add_le_add (h2 a x).le (h1 _ _ _)
        _ = d (mul a x) y := zero_add _
  · intro h
    choose R hR using h
    have counit : ∀ a y, d (mul a (R a y)) y = 0 := by
      intro a y
      rw [hR a y, refl]
    refine ⟨R, fun a y z => ?_, fun a x => ?_, counit⟩
    · rw [← hR a z]
      calc d (mul a (R a y)) z ≤ d (mul a (R a y)) y + d y z := tri _ _ _
        _ = d y z := by rw [counit, zero_add]
    · rw [← hR a (mul a x), refl]
end OMAAux_S_mo_421379

theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by exact @OMAAux_S_mo_421379.main_aux
