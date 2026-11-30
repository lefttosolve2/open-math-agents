import OMAStatements.S_mo_162901
import Mathlib.Tactic.Linarith

-- Problem: related metrics are bi-Lipschitz and share geodesics (MathOverflow 162901)
-- Credit: @yhay81
-- With z = x the defect is 2 d(x,y), which gives the bi-Lipschitz bounds; defects are
-- nonnegative by the triangle inequality, so one vanishes exactly when the other does.

open OMA.S_mo_162901 in
theorem OMA.solution : type_of% @OMA.S_mo_162901.main := by
  intro X d d₀ α β ⟨hd0, hds, hdt⟩ ⟨he0, hes, het⟩ ⟨hα, hαβ, hrel⟩
  refine ⟨fun x y => ?_, fun x y z => ?_⟩
  · obtain ⟨h1, h2⟩ := hrel x y x
    unfold defect at h1 h2
    rw [(hd0 x x).2 rfl, hds y x] at h1 h2
    rw [(he0 x x).2 rfl, hes y x] at h1 h2
    constructor <;> linarith
  · obtain ⟨h1, h2⟩ := hrel x y z
    have n1 : 0 ≤ defect d x y z := by unfold defect; linarith [hdt x y z]
    have n2 : 0 ≤ defect d₀ x y z := by unfold defect; linarith [het x y z]
    constructor
    · intro h
      rw [h] at h1
      have h3 : α * defect d₀ x y z ≤ 0 := h1
      have h4 : defect d₀ x y z ≤ 0 := by
        by_contra hc
        push Not at hc
        have := mul_pos hα hc
        linarith
      exact le_antisymm h4 n2
    · intro h
      rw [h, mul_zero] at h2
      exact le_antisymm h2 n1
