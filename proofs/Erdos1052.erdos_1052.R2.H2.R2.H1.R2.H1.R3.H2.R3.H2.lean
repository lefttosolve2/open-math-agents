import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R2.H1.R3.H2.R3
-- Credit: @ChristFollower873461
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R3_H2_R3.H2 := by
  intro P e
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hprod : (∏ q ∈ S, (1 + q ^ e q)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
    rw [Finset.prod_insert hp, Nat.factorization_mul (by omega) hprod,
      Finsupp.add_apply, Finset.filter_insert]
    split_ifs with h
    · have hnot : p ∉ S.filter (fun q => q % 3 = 2 ∧ Odd (e q)) :=
        fun hm => hp (Finset.mem_filter.mp hm).1
      have hcard : (insert p (S.filter (fun q => q % 3 = 2 ∧ Odd (e q)))).card =
          (S.filter (fun q => q % 3 = 2 ∧ Odd (e q))).card + 1 := by
        simp [hnot]
      rw [hcard]
      rcases h with ⟨hp3, k, hk⟩
      have hp2 : p ^ 2 % 3 = 1 := by
        rw [Nat.pow_mod, hp3]
      have hpe : p ^ e p % 3 = 2 := by
        rw [hk, pow_add, pow_mul, pow_one, Nat.mul_mod, Nat.pow_mod, hp2, one_pow, hp3]; rfl
      have hdvd : 3 ^ 1 ∣ 1 + p ^ e p := by
        rw [pow_one]
        omega
      have h1 : 1 ≤ (1 + p ^ e p).factorization 3 :=
        (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega)).mp hdvd
      omega
    · omega
