import OMAStatements.S_mo_503764
import Mathlib

open OMA.S_mo_503764 

theorem OMA.solution : type_of% @OMA.S_mo_503764.main := by
  intro p hp
  have := Fact.mk hp
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  have h1 : ∀ k ∈ Finset.Ico 1 p, ((k : ZMod p)) ^ (p - 1) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    apply ZMod.pow_card_sub_one_eq_one
    intro h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by omega)
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
    ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' hp.one_le, ZMod.natCast_self]
