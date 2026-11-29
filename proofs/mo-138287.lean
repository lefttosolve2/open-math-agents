import OMAStatements.S_mo_138287
import Mathlib

open OMA.S_mo_138287 in
theorem OMA.solution : type_of% @OMA.S_mo_138287.main := by
  intro a b u v w h1 h2
  cases u <;> cases v <;> cases w
  · exact absurd rfl h1
  · exact absurd rfl h1
  · show b + a + b ≤ max (2 * a + b) (a + 2 * b)
    exact le_max_of_le_right (by linarith)
  · exact absurd rfl h2
  · exact absurd rfl h2
  · show a + b + a ≤ max (2 * a + b) (a + 2 * b)
    exact le_max_of_le_left (by linarith)
  · exact absurd rfl h1
  · exact absurd rfl h1
