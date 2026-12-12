import OMAStatements.S_mse_1899525
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1899525.main := by
  intro p a b hp h
  haveI := Fact.mk hp
  have h2 : (a : ZMod p) ^ p = (b : ZMod p) ^ p := by
    have := (ZMod.intCast_eq_intCast_iff (a ^ p) (b ^ p) p).mpr h
    push_cast at this
    exact this
  rw [ZMod.pow_card, ZMod.pow_card] at h2
  have h1 : (p : ℤ) ∣ a - b := (ZMod.intCast_eq_intCast_iff_dvd_sub b a p).mp h2.symm
  have h3 : (p : ℤ) ^ 2 ∣ a ^ p - b ^ p := by simpa using dvd_sub_pow_of_dvd_sub h1 1
  exact (Int.modEq_iff_dvd.mpr h3).symm
