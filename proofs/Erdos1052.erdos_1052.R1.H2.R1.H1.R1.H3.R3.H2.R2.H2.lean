import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H2.R2
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ n : ℕ, 0 < n → ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →     (n.primeFactors.erase 2).card ≤ n.factorization 2 + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H2_R2.H2
  intro n hn h
  have lhs := congrArg (fun m => m.factorization 2) h
  rw [Nat.factorization_prod (fun p _ => by omega), Nat.factorization_mul (by norm_num) hn.ne'] at lhs
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_add, Pi.add_apply,
    Nat.Prime.factorization_self Nat.prime_two] at lhs
  have hc : (n.primeFactors.erase 2).card = ∑ p ∈ n.primeFactors, if p ≠ 2 then 1 else 0 := by
    rw [← Finset.card_filter]; congr 1; ext p; simp [and_comm]
  rw [hc]
  calc ∑ p ∈ n.primeFactors, (if p ≠ 2 then 1 else 0)
      ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        apply Finset.sum_le_sum
        intro p hp
        split_ifs with h2
        · have hpp := Nat.prime_of_mem_primeFactors hp
          have hodd : Odd (p ^ n.factorization p) := (hpp.odd_of_ne_two h2).pow
          have hev : 2 ∣ 1 + p ^ n.factorization p := by
            obtain ⟨k, hk⟩ := hodd; exact ⟨k + 1, by omega⟩
          exact (Nat.Prime.pow_dvd_iff_le_factorization (k := 1) Nat.prime_two (by omega)).mp (by simpa using hev)
        · exact Nat.zero_le _
    _ = n.factorization 2 + 1 := by rw [lhs]; ring
