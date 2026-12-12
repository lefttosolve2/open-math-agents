import OMAStatements.S_mse_926561
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_926561.main := by
  intro n p hp h2 hd
  haveI := Fact.mk hp
  have h0 : ((n ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at h0
  have hsq : IsSquare (-1 : ZMod p) := ⟨n, by linear_combination (-1 : ZMod p) * h0⟩
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  rcases hp.eq_two_or_odd with h | h
  · exact absurd h h2
  · omega
