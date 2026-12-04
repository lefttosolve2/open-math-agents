import OMAReductions.R_Erdos366_erdos_366_R3

private lemma factorization_pow_mul_pow {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (m n p : ℕ) :
    (a ^ m * b ^ n).factorization p = m * a.factorization p + n * b.factorization p := by
  simp only [Nat.factorization_mul (pow_ne_zero m ha) (pow_ne_zero n hb),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Nat.nsmul_eq_mul]

theorem OMA.solution : OMA.R_Erdos366_erdos_366_R3.H1 := by
  intro A B X Y hA hB hX hY hfull
  constructor
  · intro p hp
    obtain ⟨hpPrime, hpDvd, hne⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpPrime.factorization_pos_of_dvd hne hpDvd
    apply (hpPrime.pow_dvd_iff_le_factorization hne).mpr
    rw [factorization_pow_mul_pow hA.ne' hX.ne' 3 2 p] at hpos ⊢
    omega
  · intro p hp
    obtain ⟨hpPrime, hpDvd, hne⟩ := Nat.mem_primeFactors.mp hp
    have hpos := hpPrime.factorization_pos_of_dvd hne hpDvd
    have hBY : B ^ 2 * Y ≠ 0 := mul_ne_zero (pow_ne_zero 2 hB.ne') hY.ne'
    have hfactor : (B ^ 2 * Y).factorization p = 2 * B.factorization p + Y.factorization p := by
      simpa only [pow_one, one_mul] using factorization_pow_mul_pow hB.ne' hY.ne' 2 1 p
    rw [factorization_pow_mul_pow hB.ne' hY.ne' 3 2 p] at hpos
    have hpBY : p ∣ B ^ 2 * Y := by
      apply (hpPrime.dvd_iff_one_le_factorization hBY).mpr
      rw [hfactor]
      omega
    have hmin := (hpPrime.pow_dvd_iff_le_factorization hBY).mp
      (hfull p (hpPrime.mem_primeFactors hpBY hBY))
    apply (hpPrime.pow_dvd_iff_le_factorization hne).mpr
    rw [hfactor] at hmin
    rw [factorization_pow_mul_pow hB.ne' hY.ne' 3 2 p]
    omega
