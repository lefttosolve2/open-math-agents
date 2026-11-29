import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2

/-! Step Erdos1052.erdos_1052.R2.H1.R3.H1.R3.H3.R2.H1.
Each simple odd prime `p ∈ S` contributes the even factor `1 + p` to `∏ (1 + p^e) = 2n`, so
`2^|S| ∣ 2n` and `8 ∣ n`. The rational identity is `balance_weight` split over `{2}`, `R`, `S`,
and the `16/9` bound follows from `1 + 2^{-a} ≤ 9/8`. -/

namespace OMA.P_Erdos1052_R2_H1_R3_H1_R3_H3_R2_H1

/-- If `2 ^ k ∣ 2 * n` with `n ≠ 0`, then `k - 1 ≤ n.factorization 2`. -/
theorem le_factorization_two {n k : ℕ} (hn : n ≠ 0) (h : 2 ^ (k + 1) ∣ 2 * n) :
    k ≤ n.factorization 2 := by
  rw [pow_succ, mul_comm] at h
  have h' : 2 ^ k ∣ n := Nat.dvd_of_mul_dvd_mul_left two_pos h
  exact (Nat.prime_two.pow_dvd_iff_le_factorization hn).mp h'

end OMA.P_Erdos1052_R2_H1_R3_H1_R3_H3_R2_H1

open OMA.P_Erdos1052_R2_H1_R3_H1_R3_H3_R2_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R2.H1 := by
  intro n hn S R h4
  have hn0 : n ≠ 0 := hn.2.ne'
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hn0] at hsum
  have hSsub : S ⊆ n.primeFactors := Finset.filter_subset _ _
  -- 2-adic count
  have hdvdS : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    obtain ⟨hpf, hp2, hp1⟩ := Finset.mem_filter.mp hp
    have hpo : Odd p := (Nat.prime_of_mem_primeFactors hpf).odd_of_ne_two hp2
    rw [add_comm]
    exact even_iff_two_dvd.mp (hpo.pow (n := n.factorization p)).add_one
  have hdvd : 2 ^ S.card ∣ 2 * n :=
    hdvdS.trans (hsum ▸ Finset.prod_dvd_prod_of_subset _ _ _ hSsub)
  have ha3 : 3 ≤ n.factorization 2 :=
    le_factorization_two hn0 ((pow_dvd_pow 2 (by omega : 3 + 1 ≤ S.card)).trans hdvd)
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  -- rational split
  have hW := OMA.R_Erdos1052_erdos_1052_R2_H1_R3.balance_weight hn
  rw [← Finset.mul_prod_erase _ _ h2mem,
    ← Finset.prod_filter_not_mul_prod_filter _ (fun p => n.factorization p = 1)] at hW
  have eR : (n.primeFactors.erase 2).filter (fun p => ¬ n.factorization p = 1) = R := by
    ext p; simp [R, Finset.mem_filter, Finset.mem_erase]; tauto
  have eS : (n.primeFactors.erase 2).filter (fun p => n.factorization p = 1) = S := by
    ext p; simp [S, Finset.mem_filter, Finset.mem_erase]; tauto
  rw [eR, eS] at hW
  have hSform : ∏ p ∈ S, (1 + 1 / (p : ℚ) ^ n.factorization p) = ∏ p ∈ S, (1 + (p : ℚ)⁻¹) :=
    Finset.prod_congr rfl fun p hp => by
      rw [(Finset.mem_filter.mp hp).2.2, pow_one, one_div]
  have hRform : ∏ q ∈ R, (1 + 1 / (q : ℚ) ^ n.factorization q) =
      ∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹) :=
    Finset.prod_congr rfl fun q _ => by rw [one_div]
  rw [hSform, hRform, one_div] at hW
  have hrat : ((1 : ℚ) + ((2 : ℚ) ^ n.factorization 2)⁻¹) *
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) = 2 := by
    push_cast at hW; rw [mul_assoc]; exact hW
  refine ⟨ha3, hrat, ?_⟩
  have hX : ((2 : ℚ) ^ n.factorization 2)⁻¹ ≤ 1 / 8 := by
    rw [inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    calc (8 : ℚ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ n.factorization 2 := pow_le_pow_right₀ (by norm_num) ha3
  have hX0 : (0 : ℚ) ≤ ((2 : ℚ) ^ n.factorization 2)⁻¹ := by positivity
  set Y := (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹))
  have hY : (1 + ((2 : ℚ) ^ n.factorization 2)⁻¹) * Y = 2 := by
    simp only [Y]; rw [← mul_assoc]; exact hrat
  nlinarith
