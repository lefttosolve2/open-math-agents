import OMAStatements.S_mse_1558447
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1558447.main := by
  intro p n r s hp hp2 hpn hn hr hs
  haveI := Fact.mk hp
  have hps : (p : ℤ) ∣ r ^ 2 + s ^ 2 := (Int.natCast_dvd_natCast.mpr hpn).trans hn
  have h0 : ((r ^ 2 + s ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hps
  have hs0 : (s : ZMod p) ≠ 0 := fun h => hs ((ZMod.intCast_zmod_eq_zero_iff_dvd s p).mp h)
  push_cast at h0
  have hy : ((r : ZMod p) / s) ^ 2 = -1 := by
    rw [div_pow, div_eq_iff (pow_ne_zero 2 hs0)]
    linear_combination h0
  have h3 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hy
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  omega
