import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1 (rem_prime_ge_five card_erase2_eq_rem_add_one)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1.H1 := by
  intro n hn hd ha he hnprod hcard heq
  have hEc := card_erase2_eq_rem_add_one hn hd
  set S := (n.primeFactors.erase 2).erase 3
  rcases S.eq_empty_or_nonempty with hs | hs
  · rw [hs, Finset.prod_empty, mul_one] at heq
    field_simp at heq
    have hx3 : 3 ^ n.factorization 3 = 3 := by
      exact_mod_cast (by linarith : (3 : ℚ) ^ n.factorization 3 = 3)
    left; rw [hs, Finset.prod_empty, ha, hx3] at hnprod; exact hnprod
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by have := Finset.card_pos.mpr hs; omega : S.card = 1)
    have he2 : 2 ≤ n.factorization 3 := by
      by_contra! h1
      have : 1 ≤ ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card :=
        Finset.card_pos.mpr ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr
          ⟨by decide, Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.ne'⟩⟩,
          by norm_num [show n.factorization 3 = 1 by omega]⟩⟩
      have : S.card = 1 := by simp [hp]
      omega
    have hx9 : (9 : ℚ) ≤ 3 ^ n.factorization 3 := by
      exact_mod_cast (show 3 ^ 2 ≤ 3 ^ n.factorization 3 from Nat.pow_le_pow_right (by decide) he2)
    have hy5 : (5 : ℚ) ≤ p ^ n.factorization p := by
      exact_mod_cast (rem_prime_ge_five (by simp [hp] : p ∈ S)).2.2.2
    rw [hp, Finset.prod_singleton] at heq
    field_simp at heq
    have hxn : 3 ^ n.factorization 3 = 9 := by
      exact_mod_cast (by nlinarith : (3 : ℚ) ^ n.factorization 3 = 9)
    have hyn : p ^ n.factorization p = 5 := by
      exact_mod_cast (by nlinarith : (p : ℚ) ^ n.factorization p = 5)
    right; rw [hp, Finset.prod_singleton, ha, hxn, hyn] at hnprod; exact hnprod
