import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1

/-! The odd part of the exponent gives the required Fermat divisor. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro n hn
  rw [← Nat.factorization_def n Nat.prime_two] at hn ⊢
  let e := n.factorization 2
  let d := e / 2 ^ e.factorization 2
  have hd : ¬ 2 ∣ d := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
  have hodd : Odd d := by exact Nat.odd_iff.mpr (by omega)
  have hmul : 2 ^ e.factorization 2 * d = e := Nat.ordProj_mul_ordCompl_eq_self e 2
  have hpow : (2 ^ (2 ^ e.factorization 2) : ℕ) ^ d = 2 ^ e := by
    rw [← pow_mul, hmul]
  calc
    _ ∣ (2 ^ (2 ^ e.factorization 2) : ℕ) ^ d + 1 := by
      simpa only [one_pow] using
        hodd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ e.factorization 2) : ℕ) 1
    _ = 2 ^ e + 1 := congrArg (fun x : ℕ => x + 1) hpow
