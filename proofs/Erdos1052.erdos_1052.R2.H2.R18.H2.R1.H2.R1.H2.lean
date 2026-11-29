import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R18_H2_R1_H2_R1.H2 := by
  intro D a hodd ha
  dsimp only
  intro T hT hbal p hp hd
  have hD : 0 < D := by obtain ⟨k, hk⟩ := hodd; omega
  have hn : ¬ 2 ∣ D := by obtain ⟨k, hk⟩ := hodd; omega
  have hpow : 2 ∣ (2:ℕ)^a := dvd_pow_self _ ha.ne'
  have hm : 2 ∈ ((2:ℕ)^a * D).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left hpow _, by positivity⟩
  have he : ((2:ℕ)^a * D).factorization 2 = a := by
    simp [Nat.factorization_mul (by positivity : (2:ℕ)^a ≠ 0) hD.ne',
      Nat.prime_two.factorization_pow, Nat.factorization_eq_zero_of_not_dvd hn]
  have hf := Finset.dvd_prod_of_mem
    (fun q => 1 + q ^ ((2:ℕ)^a * D).factorization q) hm
  rw [he, Nat.add_comm 1] at hf
  have hr := dvd_mul_of_dvd_left (hd.trans hf) (44 * ∏ q ∈ T, (1+q))
  rw [hbal] at hr
  by_cases hs : p ≤ 43 * D
  · exact Or.inl hs
  right
  have htwo : ¬ p ∣ 2 := fun h => hs (by have := Nat.le_of_dvd (by decide : 0 < 2) h; omega)
  have hco : ¬ p ∣ D := fun h => hs (by have := Nat.le_of_dvd hD h; omega)
  have h43 : ¬ p ∣ 43 := fun h => hs (by have := Nat.le_of_dvd (by decide : 0 < 43) h; omega)
  rcases hp.dvd_mul.mp hr with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact (htwo h).elim
    rcases hp.dvd_mul.mp h with h | h
    · exact (htwo (hp.dvd_of_dvd_pow h)).elim
    · exact (hco h).elim
  · have ht := (hp.dvd_mul.mp h).resolve_left h43
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp ht
    have heq := ((Nat.dvd_prime (hT q hq)).mp hdq).resolve_left hp.ne_one
    simpa [heq] using hq
