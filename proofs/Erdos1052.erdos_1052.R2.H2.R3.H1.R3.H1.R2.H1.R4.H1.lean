import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4

/-!
Core-versus-support decomposition. From the balance equation, `2 ^ a + 1` divides
`2 * (2 ^ a * c) * ∏ p ∈ S, p`. For an odd prime `q` this gives
`v_q (2 ^ a + 1) ≤ v_q c + [q ∈ S]`, and summing over the primes `q ≡ 1 (mod 24)`
(as an inequality of multisets) gives the count bound.
-/

namespace W1Aux

lemma val_bound {c a : ℕ} (hc : Odd c) (ha : 0 < a) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    (2 ^ a + 1).factorization q ≤ c.factorization q + (if q ∈ S then 1 else 0) := by
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hY0 : (∏ p ∈ S, p) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hS p hp).1.ne_zero)
  have h2a0 : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hdvd : 2 ^ a + 1 ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal, OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3.sigma_power_two_times ha hc]
    exact (dvd_mul_right _ _).mul_right _
  have hle := (Nat.factorization_le_iff_dvd (d := 2 ^ a + 1) (Nat.succ_ne_zero _)
    (mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero h2a0 hc0)) hY0)).mpr hdvd q
  have hq2' : ¬ q ∣ 2 := fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
  have h2 : (2 : ℕ).factorization q = 0 := Nat.factorization_eq_zero_of_not_dvd hq2'
  have h2a : ((2 : ℕ) ^ a).factorization q = 0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => hq2' (hq.dvd_of_dvd_pow h))
  have hY : (∏ p ∈ S, p).factorization q = if q ∈ S then 1 else 0 := by
    rw [Nat.factorization_prod (fun p hp => (hS p hp).1.ne_zero), Finsupp.finsetSum_apply]
    have hterm : ∀ p ∈ S, p.factorization q = if p = q then 1 else 0 := fun p hp => by
      rw [(hS p hp).1.factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm]
    simp
  rw [Nat.factorization_mul (mul_ne_zero (by decide) (mul_ne_zero h2a0 hc0)) hY0,
    Nat.factorization_mul (by decide) (mul_ne_zero h2a0 hc0),
    Nat.factorization_mul h2a0 hc0] at hle
  simp only [Finsupp.add_apply] at hle
  rw [h2, h2a, hY] at hle
  split_ifs at hle ⊢ <;> omega

end W1Aux

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R2_H1_R4.H1
  intro c a hc ha S hS b u hbal
  have hbal' : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := hbal
  have key : Multiset.filter (fun q => q % 24 = 1) ((2 ^ a + 1).primeFactorsList : Multiset ℕ) ≤
      Multiset.filter (fun q => q % 24 = 1) (c.primeFactorsList : Multiset ℕ) +
        (S.filter (fun q => q % 24 = 1 ∧ q ∣ 2 ^ a + 1)).val := by
    rw [Multiset.le_iff_count]
    intro q
    by_cases hp : q % 24 = 1
    · rw [Multiset.count_add, Multiset.count_filter_of_pos (p := fun q => q % 24 = 1) hp,
        Multiset.count_filter_of_pos (p := fun q => q % 24 = 1) hp,
        Multiset.coe_count, Multiset.coe_count, Nat.primeFactorsList_count_eq,
        Nat.primeFactorsList_count_eq]
      by_cases hq : q.Prime
      · have hq2 : q ≠ 2 := by rintro rfl; omega
        have hb := W1Aux.val_bound hc ha S hS hbal' hq hq2
        by_cases hqS : q ∈ S
        · by_cases hd : q ∣ 2 ^ a + 1
          · have hmem : q ∈ (S.filter (fun q => q % 24 = 1 ∧ q ∣ 2 ^ a + 1)).val :=
              Finset.mem_filter.mpr ⟨hqS, hp, hd⟩
            rw [Multiset.count_eq_one_of_mem (Finset.nodup _) hmem]
            simpa [hqS] using hb
          · rw [Nat.factorization_eq_zero_of_not_dvd hd]
            exact Nat.zero_le _
        · rw [if_neg hqS, add_zero] at hb
          exact hb.trans (Nat.le_add_right _ _)
      · rw [Nat.factorization_eq_zero_of_not_prime _ hq]
        exact Nat.zero_le _
    · rw [Multiset.count_filter_of_neg (p := fun q => q % 24 = 1) hp]
      exact Nat.zero_le _
  have hcard := Multiset.card_le_card key
  rw [Multiset.card_add, ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter,
    Multiset.coe_countP, Multiset.coe_countP] at hcard
  exact hcard
