import OMAStatements.S_mse_65244
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_65244.main := by
  intro p hp hp4 hq
  haveI := Fact.mk hq
  have hq2 : 2 * p + 1 ≠ 2 := by omega
  have hsq : IsSquare (2 : ZMod (2 * p + 1)) := by
    rw [ZMod.exists_sq_eq_two_iff hq2]
    right; omega
  have h2 : (2 : ZMod (2 * p + 1)) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod (2 * p + 1)) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    have := hp.two_le
    omega
  have he := (ZMod.euler_criterion (2 * p + 1) h2).mp hsq
  have hdiv : (2 * p + 1) / 2 = p := by omega
  rw [hdiv] at he
  have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h1]
  push_cast
  rw [he, sub_self]
