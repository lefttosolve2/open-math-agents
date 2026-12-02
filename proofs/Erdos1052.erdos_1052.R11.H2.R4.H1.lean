import OMAReductions.R_Erdos1052_erdos_1052_R11_H2_R4

namespace Erdos1052R4H1Proof

private lemma two_pow_mod_five (a : ℕ) : (2 ^ a) % 5 = (2 ^ (a % 4)) % 5 := by
  have h1 : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  conv_lhs => rw [h1, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma two_pow_add_one_dvd_five_iff (a : ℕ) : a % 4 = 2 ↔ 5 ∣ 2 ^ a + 1 := by
  have hmod : (2 ^ a + 1) % 5 = (2 ^ (a % 4) + 1) % 5 := by
    rw [Nat.add_mod, two_pow_mod_five, ← Nat.add_mod]
  have hlt : a % 4 < 4 := Nat.mod_lt a (by norm_num)
  rw [Nat.dvd_iff_mod_eq_zero, hmod]
  interval_cases h : a % 4 <;> decide

end Erdos1052R4H1Proof

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R11_H2_R4.H1 := by
  intro n hUP h5 hbal
  have hn0 : n ≠ 0 := hUP.2.ne'
  have hfac5_pos : 1 ≤ n.factorization 5 :=
    Nat.Prime.factorization_pos_of_dvd Nat.prime_five hn0 h5
  have hiff : padicValNat 2 n % 4 = 2 ↔ 5 ∣ 2 ^ padicValNat 2 n + 1 :=
    Erdos1052R4H1Proof.two_pow_add_one_dvd_five_iff (padicValNat 2 n)
  refine ⟨hfac5_pos, hiff, ?_⟩
  have hterm2 : (if padicValNat 2 n % 4 = 2 then 1 else 0) ≤
      (1 + 2 ^ padicValNat 2 n).factorization 5 := by
    split_ifs with hmod
    · have hdvd : 5 ∣ 1 + 2 ^ padicValNat 2 n := by
        simpa [Nat.add_comm] using hiff.mp hmod
      exact Nat.Prime.factorization_pos_of_dvd Nat.prime_five (by positivity) hdvd
    · exact Nat.zero_le _
  set S := (n.primeFactors.erase 2).erase 5
  set F := S.filter (fun p => p ^ n.factorization p % 5 = 4)
  have hcard_le : F.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 := by
    have h1 : F.card = ∑ _p ∈ F, 1 := by simp
    have h2 : ∑ _p ∈ F, 1 ≤ ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 5 := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hmod4 : p ^ n.factorization p % 5 = 4 := (Finset.mem_filter.mp hp).2
      have hdvd : 5 ∣ 1 + p ^ n.factorization p := by omega
      exact Nat.Prime.factorization_pos_of_dvd Nat.prime_five (by positivity) hdvd
    have h3 : ∑ p ∈ F, (1 + p ^ n.factorization p).factorization 5 ≤
        ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 5 :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    omega
  omega
