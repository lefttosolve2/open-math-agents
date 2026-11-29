import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R3
-- Credit: @pawvazelk-arch

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R3.H2 := by
  intro n hn
  have hsub : (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 := by
    intro p hp
    obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
    have hv : 1 ≤ padicValNat 2 n := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_dvd_of_isUnitaryPerfect hn
    have hp2 : p ≠ 2 := OMA.R_Erdos1052_erdos_1052_R1_H2_R2.prime_ne_two_of_dvd_two_pow_add_one hv hpd
    have h2n : p ∣ 2 * n := hpd.trans (OMA.R_Erdos1052_erdos_1052_R1_H2_R2.two_pow_add_one_dvd_two_mul hn)
    have hpn : p ∣ n := (hpp.dvd_mul.mp h2n).resolve_left fun h =>
      hp2 ((Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).mp h)
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpp, hpn, hn.2.ne'⟩⟩
  have heq : n.primeFactors.erase 2 = n.primeFactors.filter (fun p => p ≠ 2) := by
    ext p
    simp [Finset.mem_erase, Finset.mem_filter, and_comm]
  refine ⟨hsub, ?_⟩
  have hle := OMA.R_Erdos1052_erdos_1052_R1.card_odd_primeFactors_le hn
  rw [← heq] at hle
  exact (Finset.card_le_card hsub).trans hle
