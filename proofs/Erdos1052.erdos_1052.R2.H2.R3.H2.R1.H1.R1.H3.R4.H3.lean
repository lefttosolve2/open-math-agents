import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4

theorem OMA.aux_main : ∀ c a : ℕ, ∀ S : Finset ℕ, Odd c → 5 ≤ a →
    let b := 2 ^ a * c
    let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
    (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
    u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
    (S.filter (fun p => p % 3 = 2)).card ≤ c.factorization 3 + 1 ∧
    (∀ q ∈ S, 2 ^ (1 + q).factorization 2 * ordCompl[2] (1 + q) = 1 + q) := by
  intro c a S hc ha b u hS heq
  refine ⟨?_, fun q _ => Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2⟩
  have hc0 : c ≠ 0 := fun h => by rw [h] at hc; exact absurd hc (by decide)
  have hp0 : (2 : ℕ) ^ a ≠ 0 := by positivity
  have hPS0 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have h3 : 3 ^ (S.filter (fun p => p % 3 = 2)).card ∣ (2 * b) * (∏ p ∈ S, p) := by
    rw [← heq, ← Finset.prod_const]
    refine Dvd.dvd.mul_left ((Finset.prod_dvd_prod_of_dvd _ _ ?_).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ S))) u
    intro p hp
    have := (Finset.mem_filter.mp hp).2
    omega
  have hle : (S.filter (fun p => p % 3 = 2)).card ≤ ((2 * b) * (∏ p ∈ S, p)).factorization 3 :=
    (Nat.prime_three.pow_dvd_iff_le_factorization
      (mul_ne_zero (mul_ne_zero (by norm_num) (mul_ne_zero hp0 hc0)) hPS0)).mp h3
  have h32 : ¬ 3 ∣ 2 := by norm_num
  have h32a : ¬ 3 ∣ 2 ^ a := fun h => h32 (Nat.prime_three.dvd_of_dvd_pow h)
  have hsum : (∏ p ∈ S, p).factorization 3 ≤ 1 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hcg : ∀ p ∈ S, p.factorization 3 = if p = 3 then 1 else 0 := by
      intro p hp
      rw [(hS p hp).1.factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hcg, Finset.sum_ite_eq']
    split_ifs <;> omega
  have hfac : ((2 * b) * (∏ p ∈ S, p)).factorization 3 =
      c.factorization 3 + (∏ p ∈ S, p).factorization 3 := by
    show ((2 * (2 ^ a * c)) * (∏ p ∈ S, p)).factorization 3 = _
    rw [Nat.factorization_mul (mul_ne_zero (by norm_num) (mul_ne_zero hp0 hc0)) hPS0,
      Nat.factorization_mul (by norm_num) (mul_ne_zero hp0 hc0),
      Nat.factorization_mul hp0 hc0]
    simp only [Finsupp.add_apply]
    rw [Nat.factorization_eq_zero_of_not_dvd h32, Nat.factorization_eq_zero_of_not_dvd h32a]
    omega
  rw [hfac] at hle
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R1_H3_R4.H3 := OMA.aux_main
