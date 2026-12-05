import OMAStatements.S_mse_1146366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1146366.main := by
  intro p a hp hp2
  haveI := Fact.mk hp
  have hp1 := hp.two_le
  have hpd : (p : ℤ) ∣ a ^ (2 * p - 1) - a := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [show 2 * p - 1 = p + (p - 1) by omega, pow_add, ZMod.pow_card, ← pow_succ', Nat.sub_add_cancel hp.one_le, ZMod.pow_card, sub_self]
  have h2 : (2 : ℤ) ∣ a ^ (2 * p - 1) - a := by
    have he : Even (a ^ (2 * p - 1) - a) := by
      rw [Int.even_sub, Int.even_pow]
      have : 2 * p - 1 ≠ 0 := by omega
      tauto
    exact he.two_dvd
  have hcop : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
  have hc : IsCoprime ((2 : ℕ) : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  have h3 : (2 * p : ℤ) ∣ a ^ (2 * p - 1) - a := by
    have := hc.mul_dvd (by exact_mod_cast h2) hpd
    exact_mod_cast this
  exact (Int.modEq_iff_dvd.mpr h3).symm
