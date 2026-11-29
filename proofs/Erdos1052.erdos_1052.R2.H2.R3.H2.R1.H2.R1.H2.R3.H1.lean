import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R3
-- Credit: @remik354
-- H1 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

lemma two_pow_odd_mod_three (e : ℕ) (he : Odd e) : (2 : ℕ) ^ e ≡ 2 [MOD 3] := by
  obtain ⟨k, rfl⟩ := he
  have h22 : (2 : ℕ) ^ 2 ≡ 1 [MOD 3] := by decide
  have h : (2 : ℕ) ^ (2 * k + 1) = 2 * ((2 : ℕ) ^ 2) ^ k := by
    rw [pow_succ, pow_mul]
    ring
  rw [h]
  calc 2 * ((2 : ℕ) ^ 2) ^ k ≡ 2 * 1 ^ k [MOD 3] := (Nat.ModEq.refl 2).mul (h22.pow k)
    _ = 2 := by simp

lemma three_dvd_one_add (p e : ℕ) (hp : p % 3 = 2) (he : Odd e) : 3 ∣ 1 + p ^ e := by
  have hp' : p ≡ 2 [MOD 3] := by
    show p % 3 = 2 % 3
    rw [hp]
  have h1 : p ^ e ≡ 2 ^ e [MOD 3] := hp'.pow e
  have h2 : (2 : ℕ) ^ e ≡ 2 [MOD 3] := two_pow_odd_mod_three e he
  have h3 : p ^ e ≡ 2 [MOD 3] := h1.trans h2
  have h4 : 1 + p ^ e ≡ 0 [MOD 3] := by
    calc 1 + p ^ e ≡ 1 + 2 [MOD 3] := (Nat.ModEq.refl 1).add h3
      _ = 3 := by norm_num
      _ ≡ 0 [MOD 3] := by decide
  exact Nat.modEq_zero_iff_dvd.mp h4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R3.H1 := by
  intro P e
  have h3 : Nat.Prime 3 := by norm_num
  have hprod : (∏ p ∈ P, (1 + p ^ e p)).factorization 3 =
      ∑ p ∈ P, (1 + p ^ e p).factorization 3 := by
    have h := Nat.factorization_prod (S := P) (g := fun p => 1 + p ^ e p)
      (fun p _ => ne_of_gt (by positivity : 0 < 1 + p ^ e p))
    have h2 := congrArg (fun F : ℕ →₀ ℕ => F 3) h
    simpa using h2
  rw [hprod]
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        apply Finset.sum_le_sum
        intro p hp
        have hp2 := (Finset.mem_filter.mp hp).2
        have hdvd : 3 ∣ 1 + p ^ e p := three_dvd_one_add p (e p) hp2.1 hp2.2
        have hpos : 0 < (1 + p ^ e p).factorization 3 :=
          h3.factorization_pos_of_dvd (by positivity) hdvd
        omega
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => Nat.zero_le _)
