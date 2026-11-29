import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2
-- Credit: @Atlascassiel

/-! `z ≡ 17 (mod 24)` forces `z ≡ 1 (mod 8)`, so `1 + z ^ e ≡ 2 (mod 4)`; and `1 + 3 = 4`.
The Fermat factor divides `2 ^ a + 1`, which divides `σ*(n) = 2 * n` (unitary divisor-sum
lemmas from reduction R1, by @adammcarter); being odd, it divides the odd part `n / 2 ^ a`. -/

namespace OMA.Erdos1052FermatOddPart

open OMA.R_Erdos1052_erdos_1052_R1

lemma factorization_two_eq_one {x : ℕ} (h : x % 4 = 2) : x.factorization 2 = 1 := by
  have hx : x = 2 * (x / 2) := by omega
  have hy : ¬ 2 ∣ x / 2 := by omega
  have hy0 : x / 2 ≠ 0 := by omega
  rw [Nat.factorization_def _ Nat.prime_two, hx, padicValNat.mul (by norm_num) hy0,
    padicValNat.self (by norm_num), padicValNat.eq_zero_of_not_dvd hy]

lemma prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne', hsum]

end OMA.Erdos1052FermatOddPart

open OMA.Erdos1052FermatOddPart in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro n z hn ha h3 hz hF
  refine ⟨?_, ?_, ?_⟩
  · apply factorization_two_eq_one
    have h8 : z ^ n.factorization z % 8 = 1 := by
      rw [Nat.pow_mod, show z % 8 = 1 by omega, one_pow, Nat.one_mod]
    omega
  · rw [h3, show (1 + 3 ^ 1 : ℕ) = 2 ^ 2 by norm_num, Nat.Prime.factorization_pow Nat.prime_two,
      Finsupp.single_eq_same]
  · have hpos : 0 < n := hn.2
    have he : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
    have h2mem : 2 ∈ n.primeFactors := by
      rw [Nat.mem_primeFactors]
      exact ⟨Nat.prime_two, Nat.dvd_of_factorization_pos (by omega), hpos.ne'⟩
    have hsig : 2 ^ padicValNat 2 n + 1 ∣ 2 * n := by
      rw [← prod_eq_two_mul hn, add_comm, ← he]
      exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) h2mem
    have h2n : 2 * n = 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      have hd : 2 ^ padicValNat 2 n ∣ n := by
        rw [← he]
        exact Nat.ordProj_dvd n 2
      conv_lhs => rw [← Nat.mul_div_cancel' hd]
      ring
    have hodd : Odd (2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1) := by
      apply Even.add_one
      exact (Nat.even_pow' (pow_pos two_pos _).ne').mpr even_two
    have hcop : Nat.Coprime (2 ^ (2 ^ (padicValNat 2 n).factorization 2) + 1)
        (2 ^ (padicValNat 2 n + 1)) := by
      apply Nat.Coprime.pow_right
      exact Nat.coprime_comm.mp (Nat.coprime_two_left.mpr hodd)
    have hdiv := hF.trans hsig
    rw [h2n] at hdiv
    exact hcop.dvd_of_dvd_mul_left hdiv
