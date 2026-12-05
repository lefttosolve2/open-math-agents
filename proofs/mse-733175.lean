import OMAStatements.S_mse_733175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_733175.main := by
  intro R _ _
  constructor
  · intro h r s hrs
    have hs : s = 1 - r := by linear_combination hrs
    rcases IsLocalRing.isUnit_or_isUnit_one_sub_self r with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (hs ▸ h1)
  · intro h
    exact IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun a => h a (1 - a) (by ring))
