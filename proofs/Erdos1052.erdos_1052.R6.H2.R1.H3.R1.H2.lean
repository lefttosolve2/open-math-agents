import OMAReductions.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1

open OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1 (card_erase2_eq_rem_add_one rem_prime_ge_five)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H2_R1_H3_R1.H2 := by
  intro n hn hd ha he hnprod hcard heq
  set S := (n.primeFactors.erase 2).erase 3
  let f (p : ℕ) : ℚ := 1 + ((p : ℚ) ^ n.factorization p)⁻¹
  have f0 (p : ℕ) : 0 ≤ f p := by dsimp [f]; positivity
  have fle {p m : ℕ} (hm : 0 < m) (hle : m ≤ p ^ n.factorization p) : f p ≤ 1 + (m : ℚ)⁻¹ :=
    add_le_add_right (inv_anti₀ (by exact_mod_cast hm) (by exact_mod_cast hle)) 1
  have hcount : (n.primeFactors.erase 2).card = S.card + 1 := card_erase2_eq_rem_add_one hn hd
  have h3 : f 3 ≤ 4 / 3 := by
    convert fle (p := 3) (by decide : 0 < 3) (Nat.pow_le_pow_right (by decide : 0 < 3) he) using 1; norm_num
  have h32 (h : 2 ≤ n.factorization 3) : f 3 ≤ 10 / 9 := by
    convert fle (p := 3) (by decide : 0 < 9) (Nat.pow_le_pow_right (by decide : 0 < 3) h) using 1; norm_num
  change (1 + ((2 : ℚ) ^ 2)⁻¹) * f 3 * (∏ p ∈ S, f p) = 2 at heq
  rw [show (1 : ℚ) + ((2 : ℚ) ^ 2)⁻¹ = 5 / 4 by norm_num] at heq
  rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h0 | h1 | h2
  · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty, mul_one] at heq; linarith
  · obtain ⟨p, hS⟩ := Finset.card_eq_one.mp h1
    obtain ⟨_, _, _, hp5⟩ := rem_prime_ge_five (by simp [hS] : p ∈ S)
    have fp : f p ≤ 6 / 5 := by convert fle (by decide : 0 < 5) hp5 using 1; norm_num
    rw [hS, Finset.prod_singleton] at heq
    have he1 : n.factorization 3 = 1 := by
      by_contra! h
      have : (5 / 4 : ℚ) * f 3 * f p ≤ 5 / 4 * (10 / 9) * (6 / 5) := by gcongr; exact h32 (by omega)
      linarith
    have hp0 : (p : ℚ) ^ n.factorization p ≠ 0 := by exact_mod_cast (by omega : p ^ n.factorization p ≠ 0)
    dsimp [f] at heq; rw [he1] at heq; field_simp [hp0] at heq
    have hpn : p ^ n.factorization p = 5 := by exact_mod_cast (show (p : ℚ) ^ n.factorization p = 5 by linarith)
    rw [hnprod, hS, Finset.prod_singleton, ha, he1, hpn]; decide
  · have he2 : 2 ≤ n.factorization 3 := by
      by_contra! h
      have hm : 3 ∈ (n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by decide,
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three, hd, hn.ne'⟩⟩, by norm_num [show n.factorization 3 = 1 by omega]⟩
      have := Finset.card_pos.mpr ⟨3, hm⟩; omega
    obtain ⟨p, q, hne, hS⟩ := Finset.card_eq_two.mp h2
    wlog hpq : p < q generalizing p q
    · exact this q p hne.symm (hS.trans (Finset.pair_comm p q)) (by omega)
    obtain ⟨_, hp5, _, hpp⟩ := rem_prime_ge_five (by simp [hS] : p ∈ S)
    obtain ⟨hqp, _, hqe, _⟩ := rem_prime_ge_five (by simp [hS] : q ∈ S)
    have hq7 : 7 ≤ q := by
      by_contra! h
      obtain rfl : q = 6 := by omega
      exact absurd hqp (by decide)
    have fp : f p ≤ 6 / 5 := by convert fle (by decide : 0 < 5) hpp using 1; norm_num
    have fq : f q ≤ 8 / 7 := by convert fle (by decide : 0 < 7) (hq7.trans (Nat.le_self_pow (by omega) _)) using 1; norm_num
    rw [hS, Finset.prod_pair hpq.ne] at heq
    have : (5 / 4 : ℚ) * f 3 * (f p * f q) ≤ 5 / 4 * (10 / 9) * (6 / 5 * (8 / 7)) := by gcongr; exact h32 he2
    linarith
