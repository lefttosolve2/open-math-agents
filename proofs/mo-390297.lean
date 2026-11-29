import OMAStatements.S_mo_390297
import Mathlib

open OMA.S_mo_390297

/-!
The asserted impossibility is false: with differences taken as first minus second modulo 7 (the
orientation of the asker's own example `(2, 3), (4, 5), (6, 7)` for `6, 6, 6`), the pairs
`(4, 7), (2, 5), (3, 6)` partition `2, ..., 7` and each difference is `-3 = 4` modulo 7.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_390297.main) := by
  intro h
  exact h ⟨4, 7, 2, 5, 3, 6, by decide, by decide, by decide, by decide⟩
