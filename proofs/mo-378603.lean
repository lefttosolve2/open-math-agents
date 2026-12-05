import OMAStatements.S_mo_378603
import Mathlib

/-!
The first identity is a polynomial identity (ring); the second compares 0 with 1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_378603.main := by
  intro x y
  exact ⟨by ring, by norm_num⟩
