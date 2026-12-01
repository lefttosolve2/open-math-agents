import OMAStatements.S_mo_116687
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_116687.main := by
  intro p hp a b
  by_cases h : a = b
  · subst b
    rw [if_pos rfl]
    apply Finset.card_eq_one.mpr
    refine ⟨a, ?_⟩
    ext x
    simp [sub_eq_zero, eq_comm]
  · rw [if_neg h, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨ha, hb⟩ := (Finset.mem_filter.mp hx).2
    exact h ((sub_eq_zero.mp ha).trans (sub_eq_zero.mp hb).symm)