import OMAStatements.S_mse_242007
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_242007.main := by
  intro p hp h3
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h3
  have hns : ¬ IsSquare (2 : ZMod p) := by
    rw [ZMod.exists_sq_eq_two_iff hp2]
    omega
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    have := Nat.le_of_dvd two_pos hd
    have := hp.two_le
    omega
  have hcase : (2 : ZMod p) ^ (p / 2) = 1 ∨ (2 : ZMod p) ^ (p / 2) = -1 := by
    first
    | exact ZMod.pow_div_two_eq_neg_one_or_one p h2
    | exact ZMod.pow_div_two_eq_neg_one_or_one h2
  have hm1 : (2 : ZMod p) ^ (p / 2) = -1 := by
    rcases hcase with h | h
    · exfalso
      apply hns
      first
      | exact (ZMod.euler_criterion p h2).mpr h
      | exact (ZMod.euler_criterion h2).mpr h
    · exact h
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [show (p - 1) / 2 = p / 2 by omega, hm1, ZMod.wilsons_lemma]
  norm_num
