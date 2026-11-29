import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2

/-! Lower bound on the 3-adic valuation of `∏ (1 + p ^ e p)` by count of `p ≡ 2 (mod 3)` with odd `e p`. -/

private lemma pow_two_mod3_odd' (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 := by
  have he : 2 ^ (2 * k) % 3 = 1 := by rw [pow_mul, Nat.pow_mod]; simp
  rw [pow_succ, Nat.mul_mod, he]

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H1_R2.H2 := by
  intro P e
  rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  calc
    (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card
        = ∑ _p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), 1 := by rw [Finset.card_eq_sum_ones]
    _ ≤ ∑ p ∈ P.filter (fun p => p % 3 = 2 ∧ Odd (e p)), (1 + p ^ e p).factorization 3 := by
        refine Finset.sum_le_sum fun p hp => ?_
        obtain ⟨_, hp3, ⟨k, hk⟩⟩ := Finset.mem_filter.mp hp
        have hpow : p ^ e p % 3 = 2 := by
          rw [hk, Nat.pow_mod, hp3]
          exact pow_two_mod3_odd' k
        have h3dvd : 3 ∣ 1 + p ^ e p := Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hpow])
        exact Nat.prime_three.factorization_pos_of_dvd (by positivity) h3dvd
    _ ≤ ∑ p ∈ P, (1 + p ^ e p).factorization 3 :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ P)
