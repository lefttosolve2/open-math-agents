import OMAStatements.S_mo_403147
import Mathlib

/-!
This is the criterion of Euler for squares modulo a prime, which is in Mathlib.
-/

theorem OMA.solution : type_of% @OMA.S_mo_403147.main := by
  intro p hp a ha
  have : Fact p.Prime := ⟨hp⟩
  exact ZMod.euler_criterion p ha
