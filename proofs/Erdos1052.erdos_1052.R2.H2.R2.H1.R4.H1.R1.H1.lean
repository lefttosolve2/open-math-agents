import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R4_H1_R1.H1 := by
  intro c S hS p r hp hr hpc hrc hdiv
  have mem_of_dvd (T : Finset ℕ) (hT : ∀ q ∈ T, Nat.Prime q)
      (t : ℕ) (ht : Nat.Prime t) (htc : ¬ t ∣ c)
      (hd : t ∣ c * ∏ q ∈ T, q) : t ∈ T := by
    have hprod := (ht.dvd_mul.mp hd).resolve_left htc
    obtain ⟨q, hq, htq⟩ := (ht.prime.dvd_finsetProd_iff id).mp hprod
    have heq : t = q := ((Nat.dvd_prime (hT q hq)).mp htq).resolve_left ht.ne_one
    exact heq ▸ hq
  have hps := mem_of_dvd S hS p hp hpc ((dvd_mul_right p r).trans hdiv)
  have hcancel : p * r ∣ p * (c * ∏ q ∈ S.erase p, q) := by
    rwa [mul_left_comm p c, Finset.mul_prod_erase S (fun q => q) hps]
  have hrs := mem_of_dvd (S.erase p) (fun q hq => hS q (Finset.mem_of_mem_erase hq))
    r hr hrc ((mul_dvd_mul_iff_left hp.ne_zero).mp hcancel)
  exact ⟨hps, Finset.mem_of_mem_erase hrs, (Finset.ne_of_mem_erase hrs).symm⟩
