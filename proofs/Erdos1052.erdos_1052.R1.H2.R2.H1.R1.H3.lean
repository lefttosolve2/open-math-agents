import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H3

1. Since `1 ≤ a`, `2 ^ a + 1` is odd and hence coprime to `2 ^ (a + 1)`, so
   `2 ^ a + 1 ∣ 2 * n = 2 ^ (a + 1) * (n / 2 ^ a)` implies `2 ^ a + 1 ∣ n / 2 ^ a`.
2. Coprimality of `q ^ e_q` with `1 + q ^ e_q` yields cross-divisibility for every `q ∈ R`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H1R1H3

theorem h3 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H3 := by
  intro n hn _
  dsimp only
  set S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  set R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  intro hbal
  have ha1 : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have h2pow : 2 ^ padicValNat 2 n ∣ n := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    exact pow_padicValNat_dvd
  have h2mul : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [pow_succ', mul_assoc, Nat.mul_div_cancel' h2pow]
  have hdvd2n : 2 ^ padicValNat 2 n + 1 ∣ 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
    rw [← h2mul]
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn
  have hcop2 : Nat.Coprime (2 ^ padicValNat 2 n + 1) (2 ^ (padicValNat 2 n + 1)) := by
    apply Nat.Coprime.pow_right
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    rw [Nat.coprime_two_right, Nat.odd_iff]
    obtain ⟨k, hk⟩ := h2p
    omega
  have hodd_dvd : 2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n :=
    hcop2.dvd_of_dvd_mul_left hdvd2n
  refine ⟨hodd_dvd, fun q hq => ?_⟩
  have hqdvd : q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) := by
    rw [hbal]
    exact ((Finset.dvd_prod_of_mem (fun r => r ^ n.factorization r) hq).mul_left _).mul_right _
  rw [← Finset.mul_prod_erase R (fun r => 1 + r ^ n.factorization r) hq] at hqdvd
  have hrearr : (1 + 2 ^ padicValNat 2 n) *
      ((1 + q ^ n.factorization q) * ∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p)) =
      (1 + q ^ n.factorization q) *
      ((1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) := by
    ring
  rw [hrearr] at hqdvd
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    simpa [add_comm] using Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (q ^ n.factorization q))
  exact hcop.dvd_of_dvd_mul_left hqdvd

end ProofR1H2R2H1R1H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1.H3 :=
  ProofR1H2R2H1R1H3.h3
