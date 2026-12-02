import OMAStatements.S_mse_2958056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2958056.main := by
  intro n hn
  haveI : Fact (2 < n) := ⟨hn⟩
  haveI : NeZero n := ⟨by omega⟩
  apply orderOf_eq_prime
  · ext; simp
  · intro h
    have h2 := congrArg Units.val h
    simp at h2
    exact ZMod.neg_one_ne_one h2
