import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3

-- Shorter version of the proof by @GiridhariPradeep.

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R3.H2 := by
  intro D z m hD hm h4 h32 hodd p hp
  obtain ⟨hp, hpm, -⟩ := Nat.mem_primeFactors.mp hp
  rcases eq_or_ne p 2 with rfl | h2
  · rw [← h4] at h32
    show 8 ∣ m
    omega
  have hz := (hp.dvd_mul.mp (h4 ▸ hpm.mul_left 4 : p ∣ D * z ^ 3)).elim
    (fun h => hodd p (hp.mem_primeFactors h hD.ne') h2) hp.dvd_of_dvd_pow
  exact (((Nat.coprime_primes hp Nat.prime_two).mpr h2).pow 3 2).dvd_of_dvd_mul_left
    (h4 ▸ (pow_dvd_pow_of_dvd hz 3).mul_left D : p ^ 3 ∣ 4 * m)
