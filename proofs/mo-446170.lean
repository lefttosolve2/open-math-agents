import OMAStatements.S_mo_446170
import Mathlib

open OMA.S_mo_446170 in
-- All claims are finite statements over ZMod 3, decided by evaluation.
theorem OMA.solution : type_of% @OMA.S_mo_446170.main := by
  unfold IsBasis2 polar LineIso Q
  refine ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
