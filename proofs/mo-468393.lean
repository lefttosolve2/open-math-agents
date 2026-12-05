import OMAStatements.S_mo_468393
import Mathlib

/-!
Disproof of mo-468393 as stated. Since `↔` binds more loosely than `→`, the body of `main` parses
as `(1 ≤ n → Set.BijOn …) ↔ (Even r ∨ n = 1 ∨ r = 1)`. For `n = 0` the left side holds vacuously,
while for `r = 3` the right side `Even 3 ∨ 0 = 1 ∨ 3 = 1` is false.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468393.main) := by
  intro h
  have h03 := (h 0 3).mp (fun h1 => absurd h1 (by norm_num))
  revert h03
  decide
