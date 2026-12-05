import OMAStatements.S_mse_1991075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1991075.main := by
  intro p hp h7
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    norm_num at h7
  have hsq : IsSquare (2 : ZMod p) := (ZMod.exists_sq_eq_two_iff hp2).mpr (Or.inr h7)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h'
    have := Nat.le_of_dvd two_pos hd
    omega
  have he := (ZMod.euler_criterion p h2).mp hsq
  rw [show (p - 1) / 2 = p / 2 by omega, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  exact he
