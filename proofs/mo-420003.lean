import OMAStatements.S_mo_420003
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_420003.main := by
  intro F
  have h : LinearMap.ker F ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simp)
  obtain ⟨v, hv, hne⟩ := (Submodule.ne_bot_iff _).mp h
  exact ⟨v, hne, LinearMap.mem_ker.mp hv⟩
