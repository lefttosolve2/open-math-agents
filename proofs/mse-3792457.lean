import OMAStatements.S_mse_3792457
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3792457.main := by
  intro p hp hp2 α hα
  haveI := Fact.mk hp
  obtain ⟨m, hm⟩ := hp.odd_of_ne_two hp2
  have h1 : (α ^ 2) ^ m = 1 := by
    rw [← pow_mul]
    have e : 2 * m = p - 1 := by omega
    rw [e]
    exact ZMod.pow_card_sub_one_eq_one hα
  have hdvd : orderOf (α ^ 2) ∣ m := orderOf_dvd_of_pow_eq_one h1
  have hm1 : 1 ≤ m := by have := hp.two_le; omega
  intro h
  rw [h] at hdvd
  have := Nat.le_of_dvd (by omega) hdvd
  omega
