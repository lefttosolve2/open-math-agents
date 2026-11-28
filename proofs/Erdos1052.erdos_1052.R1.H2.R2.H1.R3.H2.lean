import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3
import Mathlib

/-!
# Proof of Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H2

Every prime factor `q` of `2 ^ a + 1` is odd (since `1 ≤ a`) and divides `2 ^ a + 1 ∣ 2 * n`,
so `q ∣ n` and `q ∈ n.primeFactors.erase 2`. The cardinality bound follows from
`card_odd_primeFactors_le`.

Credit: @DPS0340
-/

namespace ProofR1H2R2H1R3H2

open OMA.R_Erdos1052_erdos_1052_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H2 := by
  intro n hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha1 : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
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
  refine ⟨hsub, ?_⟩
  have heq : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p; simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  exact (Finset.card_le_card hsub).trans (heq ▸ card_odd_primeFactors_le hn)

end ProofR1H2R2H1R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3.H2 :=
  ProofR1H2R2H1R3H2.h2
