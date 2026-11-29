import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @Lexovian

open OMA.R_Erdos1052_erdos_1052_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H2 := by
  intro n hn
  have hpos : 0 < n := hn.2
  have hv1 : 1 ≤ padicValNat 2 n := two_dvd_of_isUnitaryPerfect hn
  have hdvd2n : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := two_pow_add_one_dvd_two_mul hn
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro q hq
    have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd : q ∣ 2 ^ padicValNat 2 n + 1 := Nat.dvd_of_mem_primeFactors hq
    have hq_ne2 : q ≠ 2 := prime_ne_two_of_dvd_two_pow_add_one hv1 hq_dvd
    have hq_2n : q ∣ 2 * n := dvd_trans hq_dvd hdvd2n
    have hq_n : q ∣ n := by
      rcases hq_prime.dvd_mul.mp hq_2n with h2 | hn_dvd
      · exfalso
        exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp h2)
      · exact hn_dvd
    exact Finset.mem_erase.mpr ⟨hq_ne2, Nat.mem_primeFactors.mpr ⟨hq_prime, hq_n, hpos.ne'⟩⟩
  refine ⟨hsub, ?_⟩
  have hfilt : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p
    simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  calc (2 ^ padicValNat 2 n + 1).primeFactors.card
      ≤ (n.primeFactors.erase 2).card := Finset.card_le_card hsub
    _ = (n.primeFactors.filter (fun p => p ≠ 2)).card := by rw [hfilt]
    _ ≤ padicValNat 2 n + 1 := card_odd_primeFactors_le hn
