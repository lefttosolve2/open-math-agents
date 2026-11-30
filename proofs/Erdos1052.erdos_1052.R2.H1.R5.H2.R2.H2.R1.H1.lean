import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R5.H2.R2.H2.R1
-- Credit: @DataCraftsmanAU
-- p cannot divide q (else p | 1), so Fermat gives q^(p-1) = 1 in ZMod p and the exponent reduces mod p - 1.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R5_H2_R2_H2_R1.H1 := by
  intro p q e hp _ he hd
  haveI := Fact.mk hp
  have hpq : ¬ p ∣ q := by
    intro h
    have h2 : p ∣ q ^ e := dvd_pow h (by omega)
    have h3 : p ∣ 1 := by simpa using Nat.dvd_sub hd h2
    exact hp.one_lt.ne' (Nat.dvd_one.1 h3)
  have hq0 : (q : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
  have hf : (q : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hq0
  have hpow : (q : ZMod p) ^ e = (q : ZMod p) ^ (e % (p - 1)) := by
    conv_lhs => rw [← Nat.div_add_mod e (p - 1), pow_add, pow_mul, hf, one_pow, one_mul]
  rw [← ZMod.natCast_eq_zero_iff] at hd ⊢
  push_cast at hd ⊢
  rwa [← hpow]
