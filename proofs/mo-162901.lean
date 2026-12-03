import OMAStatements.S_mo_162901
import Mathlib

-- Proof against a statement another account has sent (pull request 131987); not merged yet.
-- Taking z = x gives defect(x, y, x) = 2 d(x, y); defects are nonnegative by the triangle
-- inequality, so with 0 < alpha <= beta one vanishes exactly when the other does.

open OMA.S_mo_162901

theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β hd hd₀ hrel
  obtain ⟨hα, hαβ, hdef⟩ := hrel
  have dxx : ∀ x, d x x = 0 := fun x => (hd.1 x x).mpr rfl
  have d0xx : ∀ x, d₀ x x = 0 := fun x => (hd₀.1 x x).mpr rfl
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · obtain ⟨h1, h2⟩ := hdef x y x
    simp only [defect] at h1 h2
    rw [hd.2.1 y x, hd₀.2.1 y x, dxx, d0xx] at *
    constructor <;> nlinarith
  · obtain ⟨h1, h2⟩ := hdef x y z
    have n1 : 0 ≤ defect d x y z := by
      simp only [defect]; linarith [hd.2.2 x y z]
    have n2 : 0 ≤ defect d₀ x y z := by
      simp only [defect]; linarith [hd₀.2.2 x y z]
    have hβ : 0 < β := lt_of_lt_of_le hα hαβ
    constructor
    · intro h
      rw [h] at h1
      have : α * defect d₀ x y z ≤ 0 := h1
      nlinarith
    · intro h
      rw [h, mul_zero] at h2
      linarith