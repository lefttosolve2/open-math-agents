import OMAStatements.S_mo_303140
import Mathlib

-- Gelfand-Mazur: NormedRing.algEquivComplexOfComplete.

theorem OMA.solution : type_of% @OMA.S_mo_303140.main := by
  intro A _ _ _ _ h
  exact ⟨NormedRing.algEquivComplexOfComplete
    (fun {a} => ⟨fun hu => hu.ne_zero, fun ha => h a ha⟩)⟩
