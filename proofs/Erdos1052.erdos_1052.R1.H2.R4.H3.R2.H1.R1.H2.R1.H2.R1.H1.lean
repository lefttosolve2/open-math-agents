import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R4.H3.R2.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R4.H3.R2.H1.R1.H2.R1.H2.R1
-- Credit: @NathanNT
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     ¬ Squarefree (n / 2 ^ padicValNat 2 n) → ∀ p ∈ n.primeFactors,     ∀ d : ℕ, (∃ k : ℕ, Odd k ∧ n.factorization p = d * k) →     ∀ q ∈ (1 + p ^ d).primeFactors, n.factorization q ≤       (1 + p ^ d).factorization q + (2 * n / (1 + p ^ d)).factorization q

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R1_H2_R1_H2_R1.H1 := by
  rintro n hn _ p hp d ⟨k, hk, hdk⟩ q _
  obtain ⟨hnpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hnpos.ne'] at hsum
  -- Odd multiples of the exponent preserve the shifted-power divisor.
  have hd : 1 + p ^ d ∣ 2 * n := by
    rw [← hsum]
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem (fun r : ℕ => 1 + r ^ n.factorization r) hp)
    rw [hdk, pow_mul]
    simpa using hk.nat_add_dvd_pow_add_pow 1 (p ^ d)
  have h2 : 2 * n ≠ 0 := Nat.mul_ne_zero (by decide) hnpos.ne'
  have hc : 2 * n / (1 + p ^ d) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (by omega) hd) (by omega)).ne'
  have hle := (Nat.factorization_le_iff_dvd hnpos.ne' h2).mpr (dvd_mul_left n 2) q
  have he := Nat.factorization_mul (by omega : 1 + p ^ d ≠ 0) hc
  rw [Nat.mul_div_cancel' hd] at he
  rw [he, Finsupp.add_apply] at hle
  exact hle
