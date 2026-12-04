import OMAStatements.S_mo_435656
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_435656.main := by
  refine ⟨?_, ?_⟩
  · intro G _ ⟨c, hc⟩
    have h1 : c = 1 := by
      have h := hc 1 1
      simpa using h.symm
    rw [commutator_eq_closure, Subgroup.closure_eq_bot_iff]
    intro g hg
    rw [mem_commutatorSet_iff] at hg
    obtain ⟨a, b, rfl⟩ := hg
    simp [hc a b, h1]
  · intro h
    rw [Real.one_rpow] at h
    exact lt_irrefl _ h
