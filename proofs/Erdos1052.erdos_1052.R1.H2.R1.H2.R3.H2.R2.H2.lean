import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H2
-- Credit: @trnorga

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2.H2 := by
  intro n z hn ha h3 hz hF
  have hpos : 0 < n := hn.2
  have hv : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  refine ⟨?_, ?_, ?_⟩
  · have h8 : (1 + z ^ n.factorization z) % 8 = 2 := by
      have : z ^ n.factorization z ≡ 1 [MOD 8] := by
        simpa using (show z ≡ 1 [MOD 8] by unfold Nat.ModEq; omega).pow (n.factorization z)
      unfold Nat.ModEq at this; omega
    have he : 1 + z ^ n.factorization z = 2 * ((1 + z ^ n.factorization z) / 2) := by omega
    rw [he, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega)]
  · rw [h3, Nat.factorization_def _ Nat.prime_two]
    rw [show 1 + 3 ^ 1 = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  · have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
      rw [← sum_udiv_eq_prod hpos.ne']; exact (sum_udiv_of_isUnitaryPerfect hn).2
    have h2 : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
    have hd : 1 + 2 ^ padicValNat 2 n ∣ 2 * n := by
      rw [← hbal, ← hv]; exact Finset.dvd_prod_of_mem _ h2
    set F := 2 ^ 2 ^ (padicValNat 2 n).factorization 2 + 1
    have hFodd : F.Coprime 2 := by
      rw [Nat.coprime_two_right]; exact Even.add_one (Nat.even_pow.2 ⟨even_two, by positivity⟩)
    have hFn : F ∣ n := hFodd.dvd_of_dvd_mul_left (hF.trans (by rw [add_comm]; exact hd))
    have hsplit := Nat.ordProj_mul_ordCompl_eq_self n 2
    rw [hv] at hsplit
    rw [← hsplit] at hFn
    exact (Nat.Coprime.pow_right _ hFodd).dvd_of_dvd_mul_left hFn
