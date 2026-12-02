import OMAStatements.S_mo_86542
import Mathlib

/-!
The existence part of the Krein-Milman theorem (`IsCompact.extremePoints_nonempty`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_86542.main :=
  fun _ _ _ _ hs hne => hs.extremePoints_nonempty hne
