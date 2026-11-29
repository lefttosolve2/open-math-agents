import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R4

-- Step Erdos1052.erdos_1052.R4.H1.R4.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R4.H1.R4
-- Credit: @heftystepon123-bit

open scoped BigOperators in
open Finset in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R4.H1 := by
  intro n hn
  have hbal := OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn
  have hn0 : n ≠ 0 := hn.2.ne'
  let S1 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  have h2mem : 2 ∈ n.primeFactors := by
    by_contra h2
    have hnd2 : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩)
    rcases (by omega : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ 2 ≤ n.primeFactors.card) with
      h0 | h1 | hge
    · rw [card_eq_zero.mp h0, prod_empty] at hbal; omega
    · obtain ⟨p, hp⟩ := card_eq_one.mp h1
      have hpf := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization, hp, prod_singleton] at hpf
      rw [hp, prod_singleton, hpf] at hbal
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors (hp ▸ mem_singleton_self p)
      have hpe : 2 ≤ p ^ n.factorization p := by
        have := hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors (hp ▸ mem_singleton_self p))
        exact hpp.two_le.trans (Nat.le_self_pow (by omega) p)
      omega
    · obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (show 1 < n.primeFactors.card by omega)
      have hev : ∀ r ∈ n.primeFactors, 2 ∣ 1 + r ^ n.factorization r := fun r hr =>
        (odd_one.add_odd (((Nat.prime_of_mem_primeFactors hr).odd_of_ne_two
          (fun h => h2 (h ▸ hr))).pow)).two_dvd
      have h4 : 4 ∣ 2 * n := by
        rw [← hbal]
        exact (mul_dvd_mul (hev p hp) (hev q hq)).trans
          (by rw [← prod_pair (f := fun r => 1 + r ^ n.factorization r) hpq]
              exact prod_dvd_prod_of_subset _ _ _ (insert_subset hp (singleton_subset_iff.mpr hq)))
      exact hnd2 (by omega)
  have hprod_eq : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = 2 := by
    have hfac : (∏ p ∈ n.primeFactors, ((p : ℚ) ^ n.factorization p)) = (n : ℚ) := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact_mod_cast h
    have hbalQ : (∏ p ∈ n.primeFactors, ((1 : ℚ) + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
      exact_mod_cast hbal
    have hpos : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    refine mul_right_cancel₀ hpos ?_
    rw [← hbalQ, ← hfac, ← prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)
    field_simp
    ring
  have hS1sub : S1 ⊆ n.primeFactors.erase 2 := fun p hp => by
    obtain ⟨hpP, hp2, _⟩ := mem_filter.mp hp; exact mem_erase.mpr ⟨hp2, hpP⟩
  have hprod_lt : ∏ p ∈ S1, (1 + (1 : ℚ) / (p : ℚ)) < 2 := by
    have hle : ∏ p ∈ S1, (1 + (1 : ℚ) / (p : ℚ)) ≤
        ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) := by
      calc ∏ p ∈ S1, (1 + (1 : ℚ) / (p : ℚ))
          = ∏ p ∈ S1, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) :=
            prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2.2, pow_one]
        _ ≤ ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) := by
            rw [← prod_sdiff hS1sub, mul_comm]
            exact le_mul_of_one_le_right (prod_nonneg fun _ _ => by positivity)
              (one_le_prod fun p _ => by
                have : (0 : ℚ) ≤ 1 / (p : ℚ) ^ n.factorization p := by positivity
                linarith)
    have h2gt : (1 : ℚ) < 1 + (1 : ℚ) / (2 : ℚ) ^ n.factorization 2 := by
      have : (0 : ℚ) < 1 / (2 : ℚ) ^ n.factorization 2 := by positivity
      linarith
    have hmul := mul_prod_erase n.primeFactors (fun p => 1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) h2mem
    rw [hprod_eq] at hmul
    have hnn : (0 : ℚ) < ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) :=
      prod_pos fun _ _ => by positivity
    nlinarith
  have hsum_lt : ∑ p ∈ S1, (1 : ℚ) / (p : ℚ) < 1 := by
    have h1 : ∀ T : Finset ℕ, 1 + ∑ p ∈ T, (1 : ℚ) / (p : ℚ) ≤ ∏ p ∈ T, (1 + (1 : ℚ) / (p : ℚ)) := by
      intro T
      induction T using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [sum_insert ha, prod_insert ha]
        have ha0 : (0 : ℚ) ≤ 1 / (a : ℚ) := by positivity
        have hs0 : (0 : ℚ) ≤ ∑ p ∈ s, (1 : ℚ) / (p : ℚ) := sum_nonneg fun _ _ => by positivity
        nlinarith
    linarith [h1 S1]
  refine ⟨hprod_lt, hsum_lt, ?_⟩
  let S3 := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p % 3 = 2)
  have hdvd3 : 3 ^ S3.card ∣ 2 * n := by
    rw [← hbal, ← prod_const]
    refine (prod_dvd_prod_of_dvd _ _ fun p hp => ?_).trans
      (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _))
    obtain ⟨_, _, hf, hm⟩ := mem_filter.mp hp
    rw [hf, pow_one]; omega
  have hle3 := (Nat.prime_three.pow_dvd_iff_le_factorization (by omega : 2 * n ≠ 0)).mp hdvd3
  rw [Nat.factorization_mul two_ne_zero hn0, Finsupp.add_apply,
    Nat.prime_two.factorization, Finsupp.single_eq_of_ne (by decide), zero_add] at hle3
  exact hle3
