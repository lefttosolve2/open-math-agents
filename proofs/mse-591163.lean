import OMAStatements.S_mse_591163
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_591163.main := by
  intro p hp h3
  have hpos : 1 ≤ Nat.factorial (p - 1) := Nat.factorial_pos _
  refine Nat.coprime_of_dvd fun q hq h1 h2 => ?_
  have hqp : q ≤ p := (Nat.Prime.dvd_factorial hq).mp h1
  rcases lt_or_eq_of_le hqp with hlt | heq
  · have h4 : q ∣ Nat.factorial (p - 1) := (Nat.Prime.dvd_factorial hq).mpr (by omega)
    have h5 : q ∣ Nat.factorial (p - 1) - (Nat.factorial (p - 1) - 1) := Nat.dvd_sub h4 h2
    rw [Nat.sub_sub_self hpos] at h5
    exact hq.one_lt.ne' (Nat.dvd_one.mp h5)
  · rw [heq] at h2
    haveI := Fact.mk hp
    have h6 : ((Nat.factorial (p - 1) - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h2
    rw [Nat.cast_sub hpos, ZMod.wilsons_lemma] at h6
    have h7 : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h6
    have h8 : p ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp h7
    have := Nat.le_of_dvd (by norm_num) h8
    omega
