import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2

private lemma pow_mod_four_eq_one {z : ℕ} (hz : z % 4 = 1) (k : ℕ) : z ^ k % 4 = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih, hz]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H1_R2.H2 := by
  intro n z h3 hz137 hz24 hdvd
  refine ⟨?_, ?_, ?_⟩
  · have hz4 : z % 4 = 1 := by omega
    have hpow : z ^ n.factorization z % 4 = 1 := pow_mod_four_eq_one hz4 (n.factorization z)
    have hmod : (1 + z ^ n.factorization z) % 4 = 2 := by omega
    have hne : 1 + z ^ n.factorization z ≠ 0 := by omega
    have h2 : 2 ^ 1 ∣ 1 + z ^ n.factorization z := by omega
    have h4 : ¬ 2 ^ 2 ∣ 1 + z ^ n.factorization z := by omega
    have hlo : 1 ≤ (1 + z ^ n.factorization z).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2
    have hhi : ¬ 2 ≤ (1 + z ^ n.factorization z).factorization 2 :=
      fun h => h4 ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h)
    omega
  · rw [h3]
    have h4eq : (1 + 3 ^ 1 : ℕ) = 2 ^ 2 := by norm_num
    rw [h4eq, Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
  · have hpos : 0 < z - 1 := by omega
    have hle : 2 * padicValNat 2 n ≤ z - 1 := Nat.le_of_dvd hpos hdvd
    omega
