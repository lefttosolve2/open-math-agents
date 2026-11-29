import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1

/-! Seed prime support embedding `(2 ^ v_2(n) + 1).primeFactors ⊆ n.primeFactors.erase 2`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1.H2 := by
  intro n hn ha1 hseed
  have hn0 : n ≠ 0 := hn.2.ne'
  have h2a_ge2 : 2 ≤ 2 ^ padicValNat 2 n := by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ padicValNat 2 n := Nat.pow_le_pow_right (by decide) ha1
  refine ⟨?_, by omega⟩
  intro p hp
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hpdvd := Nat.dvd_of_mem_primeFactors hp
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hev : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_right hev).mp hpdvd
    norm_num at h1
  have hpn : p ∣ n := (hpdvd.trans hseed).trans (Nat.div_dvd_of_dvd (by
    rw [← Nat.factorization_def n Nat.prime_two]; exact Nat.ordProj_dvd n 2))
  exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hpr, hpn, hn0⟩⟩
