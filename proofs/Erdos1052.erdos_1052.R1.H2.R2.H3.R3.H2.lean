import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3
import Mathlib

/-! Proof of the prime-support bound for `2 ^ padicValNat 2 n + 1`. -/

namespace ProofR1H2R2H3R3H2

open OMA.R_Erdos1052_erdos_1052_R1

theorem h2 : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H2 := by
  intro n hn _ha1
  have hnpos : 0 < n := hn.2
  have hv2 : 1 ≤ padicValNat 2 n :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hqpr : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqdvd : q ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hq
    have hq2n : q ∣ 2 * n :=
      hqdvd.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn)
    have hqne2 : q ≠ 2 := by
      rintro rfl
      have hpow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
      have h1 : 2 ∣ 1 := (Nat.dvd_add_right hpow).mp hqdvd
      omega
    have hqn : q ∣ n := by
      rcases hqpr.dvd_mul.mp hq2n with hq2 | hqn
      · exact False.elim (hqne2 ((Nat.prime_dvd_prime_iff_eq hqpr Nat.prime_two).mp hq2))
      · exact hqn
    exact Finset.mem_erase.mpr ⟨hqne2,
      Nat.mem_primeFactors.mpr ⟨hqpr, hqn, hnpos.ne'⟩⟩
  have hpowpos : 0 < 2 ^ padicValNat 2 n := by positivity
  have hne : (2 ^ padicValNat 2 n + 1).primeFactors.Nonempty :=
    Nat.nonempty_primeFactors.mpr (by omega)
  refine ⟨hsub, hne, ?_⟩
  have hsubfilter : (2 ^ padicValNat 2 n + 1).primeFactors ⊆
      n.primeFactors.filter (fun p => p ≠ 2) := by
    intro q hq
    have hqer := hsub hq
    obtain ⟨hqne2, hqpf⟩ := Finset.mem_erase.mp hqer
    exact Finset.mem_filter.mpr ⟨hqpf, hqne2⟩
  exact (Finset.card_le_card hsubfilter).trans (card_odd_primeFactors_le hn)

end ProofR1H2R2H3R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H3_R3.H2 :=
  ProofR1H2R2H3R3H2.h2
