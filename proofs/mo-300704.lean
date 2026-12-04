import OMAStatements.S_mo_300704
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_300704.main := by
  intro A _ x y
  refine ⟨?_, by simp, fun a b h => (Prod.mk.inj h).1⟩
  rw [Prod.mk.injEq]
  constructor
  · rintro ⟨_, h2⟩; exact h2.symm
  · rintro rfl; simp
