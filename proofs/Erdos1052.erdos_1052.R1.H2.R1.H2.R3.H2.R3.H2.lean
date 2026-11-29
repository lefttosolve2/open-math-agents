import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R3
-- Credit: @HomelessNoodles
-- H2 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 4 ≤ padicValNat 2 n → 4 ∣ padicValNat 2 n →     3 ≤ ordCompl[2] (padicValNat 2 n) →     2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1 ∣ 2 ^ padicValNat 2 n + 1 →     3 * 2 ^ (padicValNat 2 n).factorization 2 ≤ padicValNat 2 n ∧     2 ≤ (padicValNat 2 n).factorization 2 ∧     (2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1).primeFactors ⊆ n.primeFactors.erase 2

/-
Write a for the exponent of 2 in n and t for the exponent of 2 in a.
* a = 2 ^ t * ordCompl[2] a and the second factor is at least 3, so 3 * 2 ^ t is at most a.
* 4 divides a, so 2 ^ 2 divides a and t is at least 2.
* The balance equation gives the product of 1 + p ^ e over the prime powers p ^ e exactly
  dividing n equal to 2 n. The factor at p = 2 is 2 ^ a + 1, which is odd, so it divides n.
  The Fermat number 2 ^ (2 ^ t) + 1 divides 2 ^ a + 1, so each of its prime factors divides n,
  and it is odd, so it is not 2.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R3.H2 := by
  intro n hn h4 hdvd hcompl hF
  have hpos : 0 < n := hn.2
  have ha0 : padicValNat 2 n ≠ 0 := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h := Nat.ordProj_mul_ordCompl_eq_self (padicValNat 2 n) 2
    have hpow : 0 < 2 ^ (padicValNat 2 n).factorization 2 := by positivity
    calc 3 * 2 ^ (padicValNat 2 n).factorization 2
        ≤ ordCompl[2] (padicValNat 2 n) * 2 ^ (padicValNat 2 n).factorization 2 :=
          Nat.mul_le_mul_right _ hcompl
      _ = padicValNat 2 n := by rw [mul_comm]; exact h
  · have h22 : 2 ^ 2 ∣ padicValNat 2 n := by norm_num; exact hdvd
    exact (Nat.prime_two.pow_dvd_iff_le_factorization ha0).mp h22
  · intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ 2 ^ padicValNat 2 n + 1 := (Nat.dvd_of_mem_primeFactors hq).trans hF
    have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2n : 2 ∣ n := by
      have hpow : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
      exact (dvd_pow_self 2 ha0).trans hpow
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩
    have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
    have hcomp : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
      rw [← hprod, ← hfac]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    have hodd : Odd (2 ^ padicValNat 2 n + 1) := by
      exact Even.add_one ((Nat.even_pow' ha0).mpr even_two)
    have hcop : Nat.Coprime (2 ^ padicValNat 2 n + 1) 2 :=
      Nat.coprime_two_right.mpr hodd
    have hdn : 2 ^ padicValNat 2 n + 1 ∣ n := by
      rw [add_comm] at hcop
      rw [add_comm]
      exact hcop.dvd_of_dvd_mul_left hcomp
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      have h2odd : ¬ 2 ∣ 2 ^ padicValNat 2 n + 1 := by
        rw [← even_iff_two_dvd]
        exact Nat.not_even_iff_odd.mpr hodd
      exact h2odd hqd
    · exact Nat.mem_primeFactors.mpr ⟨hqp, hqd.trans hdn, hpos.ne'⟩
