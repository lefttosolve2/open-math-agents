import OMAStatements.S_mse_2271753
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2271753.main := by
  intro p hp x h
  haveI := Fact.mk hp
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h2 | h2
    · subst h2
      obtain ⟨k, hk⟩ := h
      generalize x ^ 4 = t at hk
      push_cast at hk
      omega
    · exact h2
  have hz : ((16 * x ^ 4 + 1 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at hz
  have hsq : IsSquare (-1 : ZMod p) := ⟨4 * (x : ZMod p) ^ 2, by linear_combination (-1) * hz⟩
  have h3 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
  omega
