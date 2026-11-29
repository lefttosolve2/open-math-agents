import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R2.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R2
-- Credit: @Lexovian

private lemma five_pow_mod_four (k : ℕ) : 5 ^ k % 4 = 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod, ih]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R2.H2 := by
  intro n hn h5
  have hnpos : n ≠ 0 := Nat.ne_of_gt hn.2
  have h5p : Nat.Prime 5 := by decide
  refine ⟨Nat.mem_primeFactors.mpr ⟨h5p, h5, hnpos⟩, ?_⟩
  set k := n.factorization 5
  have hmod : (1 + 5 ^ k) % 4 = 2 := by
    have h := five_pow_mod_four k
    omega
  have hne : 1 + 5 ^ k ≠ 0 := by positivity
  have h2dvd : 2 ^ 1 ∣ 1 + 5 ^ k := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + 5 ^ k := by omega
  have hge : 1 ≤ (1 + 5 ^ k).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization hne).mp h2dvd
  have hlt : ¬ 2 ≤ (1 + 5 ^ k).factorization 2 := fun hle =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr hle)
  omega
