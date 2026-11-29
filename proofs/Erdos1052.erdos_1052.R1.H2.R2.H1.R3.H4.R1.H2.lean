import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1

-- Step Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R2.H4.R1
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R1.H2 := by
  intro n hn ha1 hdvd
  have h2le : 2 ≤ 2 ^ padicValNat 2 n :=
    le_trans (le_refl 2) (Nat.le_self_pow (by omega) 2)
  have h2dvd_pow : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
  have h2a_dvd : 2 ^ padicValNat 2 n ∣ n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.ordProj_dvd n 2
  refine ⟨?_, by omega⟩
  intro p hp
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    have : 2 ∣ 1 := (Nat.dvd_add_right h2dvd_pow).mp hp_dvd
    omega
  have hp_n : p ∣ n := (hp_dvd.trans hdvd).trans (Nat.div_dvd_of_dvd h2a_dvd)
  exact Finset.mem_erase.mpr ⟨hp_ne2, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_n, hn.2.ne'⟩⟩
