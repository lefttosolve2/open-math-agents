import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R2

theorem L1 : ∀ (a c : ℕ) (S : Finset ℕ), 0 < a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → ∀ p ∈ S, ¬ 2 ∣ p := by
  intro a c S ha hS p hp hd
  have ha' : 1 ≤ a := Nat.succ_le_of_lt ha
  have hpow : 2 ∣ 2 ^ a := by
    simpa only [pow_one] using (pow_dvd_pow (2 : ℕ) ha')
  have hmul : 2 ∣ 2 ^ a * c := dvd_mul_of_dvd_left hpow c
  obtain ⟨hpPrime, hpNotDvd⟩ := hS p hp
  have heq : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hpPrime).mp hd
  subst p
  exact hpNotDvd hmul

theorem L2 : ∀ (p : ℕ), ¬ 2 ∣ p → 2 ^ (if p % 8 = 7 then 3 else 1) ∣ 1 + p := by
  intro p hp
  by_cases h : p % 8 = 7
  · rw [if_pos h]
    change 8 ∣ 1 + p
    refine ⟨p / 8 + 1, ?_⟩
    omega
  · rw [if_neg h]
    change 2 ∣ 1 + p
    rw [Nat.dvd_iff_mod_eq_zero] at hp
    refine ⟨p / 2 + 1, ?_⟩
    omega

theorem L3 : ∀ (S : Finset ℕ), (∀ p ∈ S, ¬ 2 ∣ p) → 2 ^ (2 * (S.filter (fun p => p % 8 = 7)).card + S.card) ∣ (∏ p ∈ S, (1 + p)) := by
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      intro hodd
      have hpodd : ¬ 2 ∣ p := hodd p (Finset.mem_insert.mpr (Or.inl rfl))
      have hSodd : ∀ q ∈ S, ¬ 2 ∣ q := by
        intro q hq
        exact hodd q (Finset.mem_insert.mpr (Or.inr hq))
      have hpfilter : p ∉ S.filter (fun q => q % 8 = 7) := by
        intro hm
        exact hp (Finset.mem_filter.mp hm).1
      have hexp :
          2 * ((insert p S).filter (fun q => q % 8 = 7)).card + (insert p S).card =
            (if p % 8 = 7 then 3 else 1) +
              (2 * (S.filter (fun q => q % 8 = 7)).card + S.card) := by
        rw [Finset.filter_insert, Finset.card_insert_of_notMem hp]
        by_cases h : p % 8 = 7
        · simp only [if_pos h, Finset.card_insert_of_notMem hpfilter]
          omega
        · simp only [if_neg h]
          omega
      rw [hexp, pow_add, Finset.prod_insert hp]
      exact mul_dvd_mul (L2 p hpodd) (ih hSodd)

theorem L4 : ∀ (S : Finset ℕ), (∀ p ∈ S, ¬ 2 ∣ p) → ¬ 2 ∣ (∏ p ∈ S, p) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simpa only [Finset.prod_empty] using (by decide : ¬ (2 : ℕ) ∣ 1)
  | @insert p S hp ih =>
      intro h hd
      rw [Finset.prod_insert hp] at hd
      rcases (Nat.prime_two.dvd_mul).mp hd with hdp | hdS
      · exact h p (Finset.mem_insert_self p S) hdp
      · exact ih (fun q hq => h q (Finset.mem_insert_of_mem hq)) hdS

theorem L5 : ∀ (k m e : ℕ), ¬ 2 ∣ m → 2 ^ e ∣ 2 ^ k * m → e ≤ k := by
  intro k
  induction k with
  | zero =>
    intro m e hm hd
    cases e with
    | zero => exact Nat.le_refl 0
    | succ e =>
      exfalso
      apply hm
      have hpow : (2 : ℕ) ∣ 2 ^ (e + 1) := by
        rw [pow_succ']
        exact ⟨2 ^ e, rfl⟩
      exact hpow.trans (by simpa only [pow_zero, one_mul] using hd)
  | succ k ih =>
    intro m e hm hd
    cases e with
    | zero => exact Nat.zero_le _
    | succ e =>
      have hmul : (2 : ℕ) * 2 ^ e ∣ 2 * (2 ^ k * m) := by
        simpa only [pow_succ', mul_assoc] using hd
      have hcancel : 2 ^ e ∣ 2 ^ k * m :=
        Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < (2 : ℕ)) hmul
      exact Nat.succ_le_succ (ih m e hm hcancel)

theorem L6 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p) → 2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ a + 1 := by
  intro c a S hc ha hS heq
  have hp : ∀ p ∈ S, ¬ 2 ∣ p := L1 a c S (by omega) hS
  have hd : 2 ^ (2 * (S.filter (fun p => p % 8 = 7)).card + S.card) ∣
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
        (∏ p ∈ S, (1 + p)) :=
    dvd_mul_of_dvd_right (L3 S hp) _
  have hR : (2 * (2 ^ a * c)) * (∏ p ∈ S, p) =
      2 ^ (a + 1) * (c * (∏ p ∈ S, p)) := by
    simp only [pow_succ', Nat.mul_assoc]
  rw [heq, hR] at hd
  have hnc : ¬ 2 ∣ c := by
    obtain ⟨u, hu⟩ := hc
    rintro ⟨v, hv⟩
    omega
  have hnm : ¬ 2 ∣ c * (∏ p ∈ S, p) := by
    intro h
    rcases (Nat.prime_two.dvd_mul).mp h with h | h
    · exact hnc h
    · exact L4 S hp h
  exact L5 (a + 1) (c * (∏ p ∈ S, p)) _ hnm hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R2.H2 := by
  exact L6
