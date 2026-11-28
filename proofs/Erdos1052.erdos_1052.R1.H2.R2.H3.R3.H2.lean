import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H3.R3.H2

Since `1 ≤ a`, `2 ^ a + 1 ≥ 3` has at least one prime factor, and every prime factor `q` is odd
and divides `2 ^ a + 1 ∣ 2 * n`, placing `(2 ^ a + 1).primeFactors ⊆ n.primeFactors.erase 2`
with cardinality bounded by `card_odd_primeFactors_le`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H3R3H2

open OMA.R_Erdos1052_erdos_1052_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H2 := by
  intro n hn ha1
  have hn0 : n ≠ 0 := hn.2.ne'
  have hdvd : 2 ^ padicValNat 2 n + 1 ∣ 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqpr := Nat.prime_of_mem_primeFactors hq
    have hqdvd := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right h2p).mp hqdvd
      omega
    have hqn : q ∣ n := (hqpr.coprime_iff_not_dvd.mpr (by
      intro h; have := Nat.le_of_dvd (by decide) h; have := hqpr.two_le; omega)).dvd_of_dvd_mul_left
      (hqdvd.trans hdvd)
    exact Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hn0⟩⟩
  have hge2 : 2 ≤ 2 ^ padicValNat 2 n + 1 := by
    have hpow : 1 ≤ 2 ^ padicValNat 2 n := Nat.one_le_pow _ _ (by decide)
    omega
  obtain ⟨q, hqpr, hqdvd⟩ := Nat.exists_prime_and_dvd (by omega : 2 ^ padicValNat 2 n + 1 ≠ 1)
  have hne : (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty :=
    ⟨q, Nat.mem_primeFactors.mpr ⟨hqpr, hqdvd, by omega⟩⟩
  have heq : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  exact ⟨hsub, hne, (Finset.card_le_card hsub).trans (heq ▸ card_odd_primeFactors_le hn)⟩

end ProofR1H2R2H3R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H2 :=
  ProofR1H2R2H3R3H2.h2
