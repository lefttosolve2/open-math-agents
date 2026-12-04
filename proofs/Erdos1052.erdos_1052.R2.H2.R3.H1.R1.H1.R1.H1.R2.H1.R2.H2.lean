import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2

theorem L1 : ∀ (p : ℕ), p.Prime → p ≠ 2 → p % 2 = 1 := by
  intro p hp hne
  by_contra h
  have hd : 2 ∣ p := ⟨p / 2, by omega⟩
  rcases (Nat.dvd_prime hp).mp hd with h₂ | h₂
  · omega
  · exact hne h₂.symm

theorem L2 : ∀ (S : Finset ℕ), (∀ p ∈ S, p % 2 = 1) →
    (Finset.prod S (fun p => p)) % 2 = 1 := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simp <;> rfl
  | @insert p S hp ih =>
      intro h
      have hS : (Finset.prod S (fun q => q)) % 2 = 1 :=
        ih (fun q hq => h q (by simp [hq]))
      have hpmod : p % 2 = 1 :=
        h p (by simp)
      rw [Finset.prod_insert hp, Nat.mul_mod, hpmod, hS] <;> rfl

theorem L3 : ∀ (p : ℕ), p % 2 = 1 → (2 : ℕ) ^ (if p % 8 = 7 then 3 else 1) ∣ 1 + p := by
  intro p hp
  by_cases h : p % 8 = 7
  · rw [if_pos h]
    change 8 ∣ 1 + p
    refine ⟨p / 8 + 1, ?_⟩
    omega
  · rw [if_neg h]
    change 2 ∣ 1 + p
    refine ⟨p / 2 + 1, ?_⟩
    omega

theorem L4 : ∀ (S : Finset ℕ), (∀ p ∈ S, p % 2 = 1) → (2 : ℕ) ^ (2 * (S.filter (fun p => p % 8 = 7)).card + S.card) ∣ Finset.prod S (fun p => 1 + p) := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hpS ih =>
    intro hodd
    have hpF : p ∉ S.filter (fun q => q % 8 = 7) := by
      intro hp
      exact hpS (Finset.mem_filter.mp hp).1
    have hexp :
        2 * ((insert p S).filter (fun q => q % 8 = 7)).card + (insert p S).card =
          (if p % 8 = 7 then 3 else 1) +
            (2 * (S.filter (fun q => q % 8 = 7)).card + S.card) := by
      by_cases h : p % 8 = 7 <;>
        simp only [Finset.filter_insert, h, if_true, if_false,
          Finset.card_insert_of_notMem hpS, Finset.card_insert_of_notMem hpF] <;>
        omega
    rw [hexp, pow_add, Finset.prod_insert hpS]
    exact mul_dvd_mul (L3 p (hodd p (Finset.mem_insert_self p S)))
      (ih (fun q hq => hodd q (Finset.mem_insert_of_mem hq)))

theorem L5 : ∀ (k m t : ℕ), t % 2 = 1 → (2 : ℕ) ^ k ∣ 2 ^ m * t → k ≤ m := by
  intro k m t ht hdiv
  by_contra h
  have hex : ∃ d : ℕ, k = (m + 1) + d := by
    refine ⟨k - (m + 1), ?_⟩
    omega
  obtain ⟨d, hk⟩ := hex
  have hpow : (2 : ℕ) ^ (m + 1) ∣ 2 ^ k := by
    refine ⟨2 ^ d, ?_⟩
    rw [hk, pow_add]
  obtain ⟨u, hu⟩ := dvd_trans hpow hdiv
  rw [pow_succ, mul_assoc] at hu
  have hne : (2 : ℕ) ^ m ≠ 0 := pow_ne_zero m (by decide)
  have htu : t = 2 * u := mul_left_cancel₀ hne hu
  omega

theorem L6 : ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) → Finset.prod (2 ^ a * c).primeFactors (fun p => 1 + p ^ (2 ^ a * c).factorization p) * Finset.prod S (fun p => 1 + p) = (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) → 2 * (S.filter (fun p => p % 8 = 7)).card + S.card ≤ a + 1 := by
  intro c a S hc ha hS heq
  have h2 : (2 : ℕ) ∣ 2 ^ a * c :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c
  have hSodd : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    obtain ⟨hprime, hn⟩ := hS p hp
    apply L1 p hprime
    intro hp2
    subst p
    exact hn h2
  have hcmod : c % 2 = 1 := by
    obtain ⟨k, hk⟩ := hc
    omega
  have ht : (c * Finset.prod S (fun p => p)) % 2 = 1 := by
    rw [Nat.mul_mod, hcmod, L2 S hSodd] <;> norm_num
  have hrhs :
      (2 * (2 ^ a * c)) * Finset.prod S (fun p => p) =
        (2 : ℕ) ^ (a + 1) * (c * Finset.prod S (fun p => p)) := by
    simp only [pow_succ', mul_assoc]
  refine L5 _ _ _ ht ?_
  rw [← hrhs, ← heq]
  exact (L4 S hSodd).trans (dvd_mul_left _ _)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2.H2 := by
  exact L6
