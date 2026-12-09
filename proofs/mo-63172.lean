import OMAStatements.S_mo_63172
import Mathlib

/-!
The covariant hom functors preserve limits, which gives one direction. Conversely they jointly
reflect limits.
-/

theorem OMA.solution : type_of% @OMA.S_mo_63172.main := by
  intro C _ J _ F c
  constructor
  · rintro ⟨hc⟩ X
    exact ⟨CategoryTheory.Limits.isLimitOfPreserves _ hc⟩
  · intro h
    exact ⟨CategoryTheory.coyonedaJointlyReflectsLimits F c
      fun X => Classical.choice (h X.unop)⟩
