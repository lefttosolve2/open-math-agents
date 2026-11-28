import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2.H1 := by
  intro n hn hu _ hm
  let a := padicValNat 2 n
  change a % 2^25 = 2^24 at hm
  have he : a = 2*(a/2) := by omega
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_of_one_le_padicValNat (by change 1 ≤ a; omega), hn.2.ne'⟩
  have hd : 2^a+1 ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    simpa [a,Nat.factorization_def n Nat.prime_two,add_comm] using
      Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r) h2
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro q hq hs
  have hq' := (dvd_mul_right q q).trans hs
  change q ∣ 2^a+1 at hq'
  have odd : Odd (2^a+1) := (even_two.pow_of_ne_zero (by omega : a ≠ 0)).add_one
  have ne : q ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr hq')
  have cop := ((Nat.coprime_primes hq Nat.prime_two).2 ne).pow_left 2
  obtain rfl := (hu q).1 ⟨hq,ne,cop.dvd_of_dvd_mul_left (by simpa [pow_two] using hs.trans hd)⟩
  rw [he,pow_mul] at hq'
  have hmod := Nat.mod_eq_zero_of_dvd hq'
  simp [Nat.add_mod, Nat.pow_mod] at hmod
