import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H1_R1_H1_R1.H1 := by
  intro u b S p t hS hbal hpS ht htp
  have h1 : t ∣ ∏ s ∈ S, (1 + s) := htp.trans (Finset.dvd_prod_of_mem (fun s => 1 + s) hpS)
  have h2 : t ∣ (2 * b) * ∏ s ∈ S, s := hbal ▸ h1.trans (dvd_mul_left _ _)
  rcases ht.dvd_mul.mp h2 with h | h
  · exact Or.inl h
  · right
    obtain ⟨s, hsS, hts⟩ := (ht.prime.dvd_finsetProd_iff _).mp h
    have hts' : t = s := (Nat.prime_dvd_prime_iff_eq ht (hS s hsS)).mp hts
    exact hts' ▸ hsS
