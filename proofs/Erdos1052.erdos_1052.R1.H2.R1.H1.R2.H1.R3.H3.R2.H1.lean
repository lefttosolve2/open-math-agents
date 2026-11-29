import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2

-- n = 4k+2 has 2-adic valuation exactly 1.
private theorem factorization_two_of_mod_four {n : ℕ} (h : n % 4 = 2) :
    n.factorization 2 = 1 := by
  have hn : n = 2 * (2 * (n / 4) + 1) := by
    have := Nat.div_add_mod n 4
    omega
  have hodd : ¬ 2 ∣ 2 * (n / 4) + 1 := by
    intro hd
    have : (2 * (n / 4) + 1) % 2 = 0 := Nat.mod_eq_zero_of_dvd hd
    omega
  have h2 : (2 : ℕ).factorization 2 = 1 := by
    have : Fact (2 : ℕ).Prime := ⟨Nat.prime_two⟩
    rw [Nat.factorization_def 2 Nat.prime_two, padicValNat_self]
  have h0 : (2 * (n / 4) + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hodd
  rw [hn, Nat.factorization_mul (by decide) (by omega), Finsupp.add_apply, h2, h0]

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H1_R3_H3_R2.H1 := by
  intro p e hp hp2 h
  apply factorization_two_of_mod_four
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  have hpow : p ^ e % 4 = 1 := by
    rcases h4 with h1 | h3
    · have : ∀ k, p ^ k % 4 = 1 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, Nat.mul_mod, ih, h1]
      exact this e
    · have he : Even e := by
        rcases h with he | h1
        · exact he
        · omega
      obtain ⟨k, rfl⟩ := he
      have hsq : p ^ 2 % 4 = 1 := by
        rw [pow_two, Nat.mul_mod, h3]
      have : ∀ j, (p ^ 2) ^ j % 4 = 1 := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ, Nat.mul_mod, ih, hsq]
      rw [show k + k = 2 * k by omega, pow_mul]
      exact this k
  rw [Nat.add_mod, hpow]
