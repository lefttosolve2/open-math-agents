import OMAStatements.S_mse_3190063
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3190063.main := by
  intro p n hp hpn x y h
  have h3 : p % 4 = 3 := by
    have := hp.two_le
    omega
  haveI := Fact.mk hp
  have hz : (x : ZMod p) ^ 2 = -(y : ZMod p) ^ 2 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (x ^ 2 + y ^ 2) p).mpr h
    push_cast at this
    linear_combination this
  have hx : (x : ZMod p) = 0 := by
    by_contra hx
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx hz h3
  have hy : (y : ZMod p) = 0 := by
    rw [hx] at hz
    have h0 : (y : ZMod p) ^ 2 = 0 := by linear_combination hz
    exact (pow_eq_zero_iff two_ne_zero).mp h0
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx, (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy⟩
