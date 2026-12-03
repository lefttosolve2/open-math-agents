import OMAStatements.S_oeis_a353717
import Mathlib

open OMA.S_oeis_a353717

theorem OMA.solution : type_of% @OMA.S_oeis_a353717.main := by
  intro a _ hb
  classical
  refine ⟨fun n => ?_, fun n => ?_⟩
  · have h : ∃ k, a k = a n := ⟨n, rfl⟩
    unfold index
    rw [dif_pos h]
    have hs := Nat.find_spec h
    have := hb.1 hs
    exact_mod_cast this
  · have h : ∃ k, a k = n := hb.2 n
    unfold index
    rw [dif_pos h]
    simpa using Nat.find_spec h
