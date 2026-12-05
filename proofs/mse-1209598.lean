import OMAStatements.S_mse_1209598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1209598.main := by
  intro p q hp hq hpq a
  have hdp : (p : ℤ) ∣ a ^ (p * q) - a ^ q - a ^ p + a := by
    haveI := Fact.mk hp
    haveI : NeZero p := ⟨hp.ne_zero⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    simp only [pow_mul, ZMod.pow_card]
    ring
  have hdq : (q : ℤ) ∣ a ^ (p * q) - a ^ q - a ^ p + a := by
    haveI := Fact.mk hq
    haveI : NeZero q := ⟨hq.ne_zero⟩
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    simp only [mul_comm p q, pow_mul, ZMod.pow_card]
    ring
  exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes hp hq).mpr hpq)).mul_dvd hdp hdq
