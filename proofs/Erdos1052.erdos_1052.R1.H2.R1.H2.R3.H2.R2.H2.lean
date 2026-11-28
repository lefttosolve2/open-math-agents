import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H2

1. `z % 24 = 17` gives `v_2(1 + z ^ e_z) = 1`; `n.factorization 3 = 1` gives `v_2(1 + 3 ^ e_3) = 2`.
2. `2 ^ (2 ^ s) + 1 ∣ 2 ^ a + 1 ∣ n / 2 ^ a` by transitivity of divisibility.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R3H2R2H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro n z hn ha4 h3 hz24 hferm
  have hz4 : z % 4 = 1 := by omega
  have hpowmod : z ^ n.factorization z % 4 = 1 := by
    rw [Nat.pow_mod, hz4, one_pow]
    norm_num
  have h2dvd : 2 ∣ 1 + z ^ n.factorization z := by omega
  have hnot4 : ¬ (2 ^ 2 ∣ 1 + z ^ n.factorization z) := by omega
  have hlo : 1 ≤ (1 + z ^ n.factorization z).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp h2dvd
  have hhi : ¬ 2 ≤ (1 + z ^ n.factorization z).factorization 2 := fun hle =>
    hnot4 ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr hle)
  have hv3 : (1 + 3 ^ n.factorization 3).factorization 2 = 2 := by
    rw [h3, pow_one]
    have : (1 + 3 : ℕ) = 2 ^ 2 := by norm_num
    rw [this, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, add_comm, ← haeq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have h2pow : 2 ^ padicValNat 2 n ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pow_padicValNat_dvd
  have h2mul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow]
  rw [h2mul] at hdvd2n
  have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := h2p
    omega
  exact ⟨by omega, hv3, hferm.trans (hcop2.dvd_of_dvd_mul_left hdvd2n)⟩

end ProofR1H2R1H2R3H2R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H2 :=
  ProofR1H2R1H2R3H2R2H2.h2
