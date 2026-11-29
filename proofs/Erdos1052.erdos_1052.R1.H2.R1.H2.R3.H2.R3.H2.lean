import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3.H2

1. `Nat.ordProj_mul_ordCompl_eq_self` with `3 ≤ ordCompl[2] a` gives `3 * 2 ^ s ≤ a`.
2. `4 ∣ a` with `4 ≤ a` forces `2 ≤ a.factorization 2`.
3. Every prime `q ∣ 2 ^ (2 ^ s) + 1 ∣ 2 ^ a + 1 ∣ 2 * n` is odd and lies in `n.primeFactors.erase 2`.

Credit: @DPS0340
-/

namespace ProofR1H2R1H2R3H2R3H2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3.H2 := by
  intro n hn ha4 h4a hu3 hferm
  have hn0 : n ≠ 0 := hn.2.ne'
  have hmul : 2 ^ (padicValNat 2 n).factorization 2 * ordCompl[2] (padicValNat 2 n) = padicValNat 2 n :=
    Nat.ordProj_mul_ordCompl_eq_self (padicValNat 2 n) 2
  have h3mul : 3 * 2 ^ (padicValNat 2 n).factorization 2 ≤ padicValNat 2 n := by
    calc 3 * 2 ^ (padicValNat 2 n).factorization 2
        = 2 ^ (padicValNat 2 n).factorization 2 * 3 := mul_comm _ _
      _ ≤ 2 ^ (padicValNat 2 n).factorization 2 * ordCompl[2] (padicValNat 2 n) :=
          Nat.mul_le_mul_left _ hu3
      _ = padicValNat 2 n := hmul
  have hs2 : 2 ≤ (padicValNat 2 n).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h4a)
  have haeq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn, add_comm, ← haeq]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
  have hsub : (2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdvd := (Nat.dvd_of_mem_primeFactors hq).trans hferm
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hqdvd
      omega
    have hqn : q ∣ n := (hqpr.coprime_iff_not_dvd.mpr (by
      intro h; have := Nat.le_of_dvd (by decide) h; have := hqpr.two_le; omega)).dvd_of_dvd_mul_left
      (hqdvd.trans hdvd)
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hn0⟩⟩
  exact ⟨h3mul, hs2, hsub⟩

end ProofR1H2R1H2R3H2R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3.H2 :=
  ProofR1H2R1H2R3H2R3H2.h2
