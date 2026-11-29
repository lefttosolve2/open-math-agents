import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H2.R1.H1.R3
-- Credit: @SeeingBlue
-- H2 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R1_H1_R3.H2 := by
  intro P e
  have key : ∀ p : ℕ, p % 3 = 2 → Odd (e p) → 3 ∣ 1 + p ^ e p := by
    intro p hp hodd
    have h3 : ((1 + p ^ e p : ℕ) : ZMod 3) = 0 := by
      push_cast
      have hp3 : (p : ZMod 3) = 2 := by
        have h : p ≡ 2 [MOD 3] := hp
        rwa [← ZMod.natCast_eq_natCast_iff] at h
      rw [hp3]
      obtain ⟨k, hk⟩ := hodd
      rw [hk, pow_succ, pow_mul]
      have h4 : ((2 : ZMod 3) ^ 2) = 1 := by decide
      rw [h4, one_pow, one_mul]
      decide
    exact (ZMod.natCast_eq_zero_iff _ _).mp h3
  have hfact : ∀ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)),
      1 ≤ (1 + p ^ e p).factorization 3 := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hdvd : 3 ∣ 1 + p ^ e p := key p hp.2.1 hp.2.2
    exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_three (by omega)).mp hdvd
  calc (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
      = ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by simp
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum hfact
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun p _ _ => Nat.zero_le _)
    _ = (∏ p ∈ P, (1 + p ^ e p)).factorization 3 :=
        (Nat.factorization_prod_apply (fun p _ => by omega)).symm
