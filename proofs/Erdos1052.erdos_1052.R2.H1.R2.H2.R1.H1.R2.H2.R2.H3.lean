import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R2.H3 := by
  intro p q e hp hq hne hd
  have hfermat := Nat.ModEq.pow_totient ((Nat.coprime_primes hq hp).mpr hne)
  rw [Nat.totient_prime hp] at hfermat
  have hpow : q ^ e ≡ q ^ (e % (p - 1)) [MOD p] := by
    have h := (hfermat.pow (e / (p - 1))).mul_left (q ^ (e % (p - 1)))
    simpa only [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] using h
  exact Nat.modEq_zero_iff_dvd.mp ((hpow.add_left 1).trans (Nat.modEq_zero_iff_dvd.mpr hd))
