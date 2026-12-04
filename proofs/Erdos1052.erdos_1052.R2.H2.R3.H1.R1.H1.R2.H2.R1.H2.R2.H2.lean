import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H2_R2

theorem L1 : ∀ (p : ℕ), ¬ 2 ∣ p → (2 : ℕ) ^ (if p % 8 = 7 then 3 else 1) ∣ 1 + p := by
  intro p hp
  by_cases h7 : p % 8 = 7
  · rw [if_pos h7]
    change 8 ∣ 1 + p
    refine ⟨p / 8 + 1, ?_⟩
    omega
  · rw [if_neg h7]
    change 2 ∣ 1 + p
    have hodd : p % 2 = 1 := by
      by_contra h
      apply hp
      refine ⟨p / 2, ?_⟩
      omega
    refine ⟨(1 + p) / 2, ?_⟩
    omega

theorem L2 : ∀ (S : Finset ℕ), (∀ (p : ℕ), p ∈ S → ¬ 2 ∣ p) → (2 : ℕ) ^ (2 * (S.filter (fun p => p % 8 = 7)).card + S.card) ∣ Finset.prod S (fun p => 1 + p) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert p T hp ih =>
      intro h
      have hT : ∀ q : ℕ, q ∈ T → ¬ 2 ∣ q := by
        intro q hq
        exact h q (Finset.mem_insert.mpr (Or.inr hq))
      have hpfilter : p ∉ T.filter (fun q => q % 8 = 7) := by
        intro hm
        exact hp (Finset.mem_filter.mp hm).1
      have hd := mul_dvd_mul (L1 p (h p (Finset.mem_insert_self p T))) (ih hT)
      rw [← pow_add] at hd
      have he :
          2 * ((insert p T).filter (fun q => q % 8 = 7)).card + (insert p T).card =
            (if p % 8 = 7 then 3 else 1) + (2 * (T.filter (fun q => q % 8 = 7)).card + T.card) := by
        by_cases h7 : p % 8 = 7 <;>
          simp only [Finset.filter_insert, h7, if_true, if_false,
            Finset.card_insert_of_notMem hp, Finset.card_insert_of_notMem hpfilter] <;>
          omega
      rw [he, Finset.prod_insert hp]
      exact hd

theorem L3 : ∀ (S : Finset ℕ), (∀ (p : ℕ), p ∈ S → ¬ 2 ∣ p) → ¬ 2 ∣ Finset.prod S (fun p => p) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      norm_num
  | @insert a S ha ih =>
      intro h hd
      rw [Finset.prod_insert ha] at hd
      rcases Nat.prime_two.dvd_mul.mp hd with hda | hdS
      · exact h a (Finset.mem_insert_self a S) hda
      · exact ih (fun p hp => h p (Finset.mem_insert_of_mem hp)) hdS

theorem L4 : ∀ (k n m : ℕ), ¬ 2 ∣ m → (2 : ℕ) ^ k ∣ 2 ^ n * m → k ≤ n := by
  intro k n m hm hdvd
  by_contra hkn
  have he : n + 1 + (k - (n + 1)) = k := by omega
  have hpow : (2 : ℕ) ^ (n + 1) ∣ 2 ^ k := by
    refine ⟨(2 : ℕ) ^ (k - (n + 1)), ?_⟩
    rw [← pow_add, he]
  obtain ⟨t, ht⟩ := dvd_trans hpow hdvd
  rw [pow_succ (2 : ℕ) n, mul_assoc] at ht
  have hn : (2 : ℕ) ^ n ≠ 0 := by positivity
  exact hm ⟨t, mul_left_cancel₀ hn ht⟩

theorem L5 : ∀ (c a p : ℕ), 0 < a → Nat.Prime p → ¬ p ∣ 2 ^ a * c → ¬ 2 ∣ p := by
  intro c a p ha hp hnp
  let b : ℕ := a - 1
  have hab : a = b + 1 := by
    dsimp [b]
    omega
  have htwo : 2 ∣ 2 ^ a * c := by
    rw [hab, pow_succ]
    refine ⟨2 ^ b * c, ?_⟩
    ac_rfl
  intro h
  rcases (Nat.dvd_prime hp).mp h with heq | heq
  · omega
  · apply hnp
    rw [← heq]
    exact htwo

theorem L6 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ (p : ℕ), p ∈ S → Nat.Prime p ∧ ¬ p ∣ 2 ^ a * c) → Finset.prod (2 ^ a * c).primeFactors (fun p => 1 + p ^ (2 ^ a * c).factorization p) * Finset.prod S (fun p => 1 + p) = (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) → 2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ a + 1 := by
  intro c a S hc ha hS hbal
  have ha0 : 0 < a := by omega
  have hn : ∀ (p : ℕ), p ∈ S → ¬ 2 ∣ p := by
    intro p hp
    exact L5 c a p ha0 (hS p hp).1 (hS p hp).2
  have hc2 : ¬ 2 ∣ c := by
    obtain ⟨k, hk⟩ := hc
    rintro ⟨j, hj⟩
    omega
  have hco : ¬ 2 ∣ c * Finset.prod S (fun p => p) := by
    intro h
    exact (Nat.prime_two.dvd_mul.mp h).elim hc2 (L3 S hn)
  let U : ℕ :=
    Finset.prod (2 ^ a * c).primeFactors (fun p => 1 + p ^ (2 ^ a * c).factorization p)
  change U * Finset.prod S (fun p => 1 + p) =
    (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) at hbal
  have hd := dvd_mul_of_dvd_right (L2 S hn) U
  have hpow :
      (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) =
        (2 : ℕ) ^ (a + 1) * (c * Finset.prod S (fun p => p)) := by
    rw [pow_succ]
    ac_rfl
  rw [hbal, hpow] at hd
  exact L4 _ (a + 1) _ hco hd

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1_H2_R2.H2 := by
  intro c a S hc ha hS hbal
  exact L6 c a S hc ha hS hbal
