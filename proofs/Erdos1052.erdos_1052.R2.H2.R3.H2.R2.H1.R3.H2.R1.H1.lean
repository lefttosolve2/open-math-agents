import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R1.H1
-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R1.H1 := by
  intro q m t hq hm1 hmq ht hX
  have hsplit : 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
  have hpow : 2 ^ (1 + q).factorization 2 ≡ 2 ^ ((1 + q).factorization 2 % t) [MOD m] := by
    conv_lhs => rw [← Nat.div_add_mod ((1 + q).factorization 2) t, pow_add, pow_mul]
    have h0 := ht.pow ((1 + q).factorization 2 / t)
    rw [one_pow] at h0
    have h3 := h0.mul_right (2 ^ ((1 + q).factorization 2 % t))
    rwa [one_mul] at h3
  have hX' : 2 ^ ((1 + q).factorization 2 % t) * ordCompl[2] (1 + q) ≡ 1 [MOD m] := by
    unfold Nat.ModEq
    rw [hX, Nat.mod_eq_of_lt hm1]
  have h1 : 1 + q ≡ 1 + 0 [MOD m] := by
    rw [add_zero]
    calc 1 + q = 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) := hsplit.symm
      _ ≡ 2 ^ ((1 + q).factorization 2 % t) * ordCompl[2] (1 + q) [MOD m] := hpow.mul_right _
      _ ≡ 1 [MOD m] := hX'
  have hdvd : m ∣ q := (Nat.modEq_zero_iff_dvd).mp (Nat.ModEq.add_left_cancel' 1 h1)
  rcases hq.eq_one_or_self_of_dvd m hdvd with h | h <;> omega

