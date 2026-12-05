import OMAStatements.S_mo_157564
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_157564.main := by
  intro a σ ha
  have hs : Summable a := ha.of_norm
  exact ⟨(Equiv.summable_iff σ).2 hs, Equiv.tsum_eq σ a⟩
