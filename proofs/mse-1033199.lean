import OMAStatements.S_mse_1033199
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1033199.main := by
  intro n hn h
  have hp := Nat.minFac_prime (by omega : n ≠ 1)
  haveI := Fact.mk hp
  have hpn : n.minFac ∣ n := Nat.minFac_dvd n
  have h1 : (2 : ZMod n.minFac) ^ n = 1 := by
    have h' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.of_dvd hpn h)
    push_cast at h'
    exact h'
  have h2ne : (2 : ZMod n.minFac) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at h1
    exact zero_ne_one h1
  have hd1 : orderOf (2 : ZMod n.minFac) ∣ n := orderOf_dvd_of_pow_eq_one h1
  have hd2 : orderOf (2 : ZMod n.minFac) ∣ n.minFac - 1 := ZMod.orderOf_dvd_card_sub_one h2ne
  have hp2 := hp.two_le
  have hdpos : 0 < orderOf (2 : ZMod n.minFac) := Nat.pos_of_dvd_of_pos hd1 (by omega)
  have hdlt : orderOf (2 : ZMod n.minFac) < n.minFac := by
    have := Nat.le_of_dvd (by omega) hd2
    omega
  by_cases hd : orderOf (2 : ZMod n.minFac) = 1
  · rw [orderOf_eq_one_iff] at hd
    have h10 : (1 : ZMod n.minFac) = 0 := by linear_combination hd
    exact one_ne_zero h10
  · have hmin := Nat.minFac_le_of_dvd (by omega : 2 ≤ orderOf (2 : ZMod n.minFac)) hd1
    omega
