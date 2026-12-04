import OMAStatements.S_mo_300704
import Mathlib

-- Componentwise: -x = y is the same as y = -x, double negation is the identity, and the first component of
-- (z, -z) determines z.
theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ?_, ?_⟩
  · simp only [Prod.mk.injEq] at h
    exact h.2.symm
  · subst h
    simp
  · simp
  · intro a b hab
    simp only [Prod.mk.injEq] at hab
    exact hab.1
