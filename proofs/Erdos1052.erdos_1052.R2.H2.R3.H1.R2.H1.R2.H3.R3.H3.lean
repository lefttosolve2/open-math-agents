import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2_H3_R3.H3 := by
  intro n ha hprod
  have hn : n ≠ 0 := by
    rintro rfl
    simp at ha
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2
  have hsplit : 2 * n = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    have h := Nat.ordProj_mul_ordCompl_eq_self n 2
    calc 2 * n = 2 * (2 ^ n.factorization 2 * (n / 2 ^ n.factorization 2)) := by rw [h]
      _ = 2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by ring
  have hodd : Odd (2 ^ n.factorization 2 + 1) := by
    obtain ⟨k, hk⟩ : ∃ k, n.factorization 2 = k + 1 := ⟨n.factorization 2 - 1, by omega⟩
    rw [hk]
    exact ⟨2 ^ k, by ring⟩
  have hcop : Nat.Coprime (2 ^ n.factorization 2 + 1) (2 ^ (n.factorization 2 + 1)) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_two_right]
    exact hodd
  have hd' : 2 ^ n.factorization 2 + 1 ∣
      2 ^ (n.factorization 2 + 1) * (n / 2 ^ n.factorization 2) := by
    rw [← hsplit, Nat.add_comm (2 ^ n.factorization 2) 1]
    exact hd
  exact hcop.dvd_of_dvd_mul_left hd'
