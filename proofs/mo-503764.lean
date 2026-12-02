import OMAStatements.S_mo_503764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_503764.main := by
  intro p hp
  have := Fact.mk hp
  rw [← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
  push_cast
  have h : ∀ k ∈ Finset.Ico 1 p, ((k : ZMod p)) ^ (p - 1) = 1 := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    apply ZMod.pow_card_sub_one_eq_one
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2 h0
  rw [Finset.sum_congr rfl h]
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hp.one_le]
  simp
