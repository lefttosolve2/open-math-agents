import OMAStatements.S_oeis_a396884
import Mathlib

/-!
# Proof of OEIS A396884

Verifies the listed values `a 1` through `a 9` for `OMA.S_oeis_a396884.a` directly by
definitional equality.
-/

theorem OMA.solution : type_of% @OMA.S_oeis_a396884.main :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
