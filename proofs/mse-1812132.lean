import OMAStatements.S_mse_1812132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1812132.main := by
  intro K V W _ _ _ _ _ _ _
  first
    | exact LinearEquiv.nonempty_equiv_iff_finrank_eq
    | exact ⟨fun ⟨e⟩ => e.finrank_eq, fun h => ⟨LinearEquiv.ofFinrankEq _ _ h⟩⟩
