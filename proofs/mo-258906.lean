import OMAStatements.S_mo_258906
import Mathlib

/-!
Both sides equal `f x * f y`: expand with `map_mul` and use idempotence `f (f z) = f z`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_258906.main := by
  intro G _ f hid x y
  rw [map_mul, map_mul, hid, hid]
