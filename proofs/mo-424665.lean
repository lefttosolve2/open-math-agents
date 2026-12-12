import OMAStatements.S_mo_424665
import Mathlib

/-!
# Proof of mo-424665

Exhibits the identity function on `ZMod 3`, which is harmonic on the 3-cycle
and separates `0` and `1`.
-/

open OMA.S_mo_424665

theorem OMA.solution : type_of% @OMA.S_mo_424665.main := by
  exact ⟨id, by decide⟩
