import OMAStatements.S_mse_4767550

open OMA.S_mse_4767550

private lemma nu_eq_zero_of_large_prime {M : Finset ℕ} (hM : IsLcmClosed M)
    {p : ℕ} (hp : M.sup id < p) : nu p M = 0 := by
  refine Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => ?_)
  have hlt : m < p := lt_of_le_of_lt (Finset.le_sup (f := id) hm) hp
  have hpos : 0 < m := hM.2.1 m hm
  have hndvd : ¬ p ∣ m := fun hd => not_le_of_gt hlt (Nat.le_of_dvd hpos hd)
  rw [padicValNat.eq_zero_of_not_dvd hndvd]

private lemma padicValNat_two_four : padicValNat 2 4 = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := padicValNat.prime_pow (p := 2) 2
  norm_num at h
  exact h

private lemma padicValNat_two_eight : padicValNat 2 8 = 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := padicValNat.prime_pow (p := 2) 3
  norm_num at h
  exact h

theorem OMA.solution : type_of% @OMA.S_mse_4767550.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M hM
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (M.sup id + 1)
    refine ⟨p, hp, ?_⟩
    unfold Conj1At
    rw [nu_eq_zero_of_large_prime hM (Nat.lt_of_succ_le hge)]
    simp
  · intro M hM
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (M.sup id + 1)
    refine ⟨p, hp, ?_⟩
    unfold Conj2At
    rw [nu_eq_zero_of_large_prime hM (Nat.lt_of_succ_le hge)]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    exact Finset.sum_nonneg fun m _ => Nat.cast_nonneg _
  · refine ⟨{1, 4}, ?_, ?_⟩
    · refine ⟨by simp, ?_, ?_⟩
      · intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl <;> norm_num
      · intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
    · intro p hp hpos
      have hp2 : p = 2 := by
        by_contra hne
        have hndvd : ∀ m ∈ ({1, 4} : Finset ℕ), ¬ p ∣ m := by
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl
          · exact fun h => hp.ne_one (Nat.dvd_one.mp h)
          · intro h
            have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 2 from h)
            exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        have hnu : nu p {1, 4} = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => by
            rw [padicValNat.eq_zero_of_not_dvd (hndvd m hm)])
        omega
      subst hp2
      unfold Conj1At
      have hnu : nu 2 {1, 4} = 2 := by
        unfold nu
        simp [padicValNat_two_four]
      have hcard : ({1, 4} : Finset ℕ).card = 2 := by decide
      have hfilt : (({1, 4} : Finset ℕ).filter (fun m => 2 ∣ m)).card = 1 := by decide
      rw [hnu, hcard, hfilt]
      norm_num
  · refine ⟨{1, 2, 8}, ?_, ?_⟩
    · refine ⟨by simp, ?_, ?_⟩
      · intro m hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> norm_num
      · intro a ha b hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> norm_num
    · intro p hp hpos
      have hp2 : p = 2 := by
        by_contra hne
        have hndvd : ∀ m ∈ ({1, 2, 8} : Finset ℕ), ¬ p ∣ m := by
          intro m hm
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          · exact fun h => hp.ne_one (Nat.dvd_one.mp h)
          · exact fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
          · intro h
            have h2 : p ∣ 2 := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from h)
            exact hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
        have hnu : nu p {1, 2, 8} = 0 :=
          Nat.eq_zero_of_le_zero (Finset.sup_le fun m hm => by
            rw [padicValNat.eq_zero_of_not_dvd (hndvd m hm)])
        omega
      subst hp2
      unfold Conj2At
      have hnu : nu 2 {1, 2, 8} = 3 := by
        unfold nu
        simp [padicValNat_two_eight]
      have hcard : ({1, 2, 8} : Finset ℕ).card = 3 := by decide
      have hsum : ∑ m ∈ ({1, 2, 8} : Finset ℕ), (padicValNat 2 m : ℚ) = 4 := by
        simp [padicValNat_two_eight]
        norm_num
      rw [hnu, hcard, hsum]
      norm_num
