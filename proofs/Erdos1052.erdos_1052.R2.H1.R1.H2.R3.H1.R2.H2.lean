import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2

-- Step Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R3.H1.R2
-- Credit: @huddster2000
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

-- Proof idea: induction on P. Each p with p % 3 = 2 and e p odd has 3 ∣ 1 + p ^ e p, adding at least
-- one to the 3-adic valuation of the product.

lemma OMA.three_dvd_one_add_pow (p k : ℕ) (h : p % 3 = 2) : 3 ∣ 1 + p ^ (2 * k + 1) := by
  have hsq : p ^ 2 % 3 = 1 := by
    rw [Nat.pow_mod, h]
  have hp : p ^ (2 * k + 1) % 3 = 2 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, one_pow, h]
    norm_num
  omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2.H2 := by
  intro P e
  induction P using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hs : ∏ p ∈ s, (1 + p ^ e p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
    rw [Finset.prod_insert ha, Nat.factorization_mul (by positivity) hs, Finsupp.add_apply,
      Finset.filter_insert]
    split_ifs with hf
    · rw [Finset.card_insert_of_notMem (fun h => ha (Finset.mem_filter.1 h).1)]
      have h1 : 1 ≤ (1 + a ^ e a).factorization 3 := by
        obtain ⟨h3, k, hk⟩ := hf
        apply (Nat.prime_three.dvd_iff_one_le_factorization (by positivity)).1
        rw [hk]
        exact OMA.three_dvd_one_add_pow a k h3
      omega
    · omega
