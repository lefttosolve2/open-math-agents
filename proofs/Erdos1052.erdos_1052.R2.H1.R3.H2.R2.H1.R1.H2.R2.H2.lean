import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R2_H1_R1_H2_R2.H2 := by
  intro p e hp hne hmod hodd
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpos : 1 + p ^ e ≠ 0 := by omega
  obtain ⟨t, ht⟩ := hodd
  have hsq : p ^ 2 % 4 = 1 := by
    rw [pow_two, Nat.mul_mod, hmod]
  have hpow : ∀ n, (p ^ 2) ^ n % 4 = 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.mul_mod, ih, hsq]
  have h4mod : (1 + p ^ e) % 4 = 0 := by
    rw [ht, pow_succ, pow_mul, Nat.add_mod, Nat.mul_mod, hpow, hmod]
  have h4 : 2 ^ 2 ∣ 1 + p ^ e := Nat.dvd_iff_mod_eq_zero.mpr h4mod
  rw [Nat.factorization_def _ Nat.prime_two]
  exact (padicValNat_dvd_iff_le hpos).mp h4
