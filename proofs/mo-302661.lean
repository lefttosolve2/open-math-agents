import OMAStatements.S_mo_302661
import Mathlib

open OMA.S_mo_302661

theorem OMA.solution : type_of% @OMA.S_mo_302661.main := by
  intro p q a b hp hq h1 h2
  have e : p + q = (a + b) ^ 2 + 1 := by subst h1; subst h2; ring
  exact ⟨e, by subst h1; subst h2; push_cast; ring, a + b, e⟩
