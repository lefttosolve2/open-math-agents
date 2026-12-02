import OMAStatements.S_mo_157564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ h
  exact ⟨(σ.summable_iff).2 (Summable.of_norm h), σ.tsum_eq a⟩
