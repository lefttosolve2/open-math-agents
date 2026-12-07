import OMAStatements.S_mse_3223700
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3223700.main := by
  intro G _ a p hp ha m
  have h1 : (a ^ m) ^ p = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← ha, pow_orderOf_eq_one, one_zpow]
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rcases hp.eq_one_or_self_of_dvd _ h2 with h | h
  · left
    exact orderOf_eq_one_iff.mp h
  · right
    exact h
