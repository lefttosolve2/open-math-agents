import OMAStatements.S_mse_113879
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_113879.main := by
  intro n hP
  have hn1 : n ≠ 1 := by
    rintro rfl
    norm_num at hP
  obtain ⟨-, hn⟩ := Nat.prime_of_pow_sub_one_prime hn1 hP
  haveI := Fact.mk hn
  have h2 : 2 ≤ 2 ^ n := Nat.le_self_pow hn.ne_zero 2
  apply (Nat.modEq_iff_dvd' h2).mp
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact (ZMod.pow_card (2 : ZMod n)).symm
