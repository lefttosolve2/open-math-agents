import OMAStatements.S_mo_435656
import Mathlib

open MeasureTheory
open scoped commutatorElement Matrix

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  refine ⟨fun G _ ⟨c, hc⟩ => ?_, by simp⟩
  have hc1 : c = 1 := by rw [← hc 1 1]; simp
  rw [eq_bot_iff, commutator_def, Subgroup.commutator_le]
  intro a _ b _
  rw [hc a b, hc1]
  exact Subgroup.one_mem _
