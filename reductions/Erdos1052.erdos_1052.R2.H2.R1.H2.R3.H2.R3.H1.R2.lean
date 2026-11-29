import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3

-- Exclude divisibility patterns in the odd exponent using forced prime factors.
-- The primes 19 and 79 would both contribute 5 when 27 divides the exponent.
-- For 35, 99 and 143, a prime would occur both in 2^a + 1 and in a shift.

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3

def H1 : Prop :=
  ∀ k₀ j : ℕ, 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((8388608 : ℚ) / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1))
          (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 ≤ j - 1 →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      (¬ 9 ∣ a) → (¬ 35 ∣ a) → (¬ 143 ∣ a) →
      S'.card ≤ M

def H2 : Prop :=
  ∀ k₀ j : ℕ, 2 ≤ k₀ → 2 ≤ j → 2 ^ (k₀ - 1) < 3 ^ j →
    (3 : ℚ) ^ j / (2 : ℚ) ^ (k₀ - 1) ≤
      ((8388608 : ℚ) / 5803245) *
        min (((3 : ℚ) / 2) ^ (j - 1))
          (∏ t ∈ Finset.Icc 1 (j - 1), ((3 : ℚ) ^ t / ((3 : ℚ) ^ t - 2))) →
    ∃ M : ℕ, ∀ a : ℕ, ∀ S' : Finset ℕ,
      k₀ ≤ a → Odd a → a.factorization 3 ≤ j - 1 →
      Squarefree (ordCompl[3] (2 ^ a + 1)) →
      1 ≤ S'.card → S'.card ≤ a + 1 - k₀ →
      (∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3) →
      ordCompl[3] (2 ^ a + 1) ∣ ∏ p ∈ S', p →
      (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) = 2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p →
      9 ∣ a → (¬ 27 ∣ a) → (¬ 11 ∣ a) → (¬ 35 ∣ a) → (¬ 143 ∣ a) → 4 ≤ j →
      S'.card ≤ M

lemma lift_seed {a d p : ℕ} (ha : Odd a) (hd : d ∣ a) (hp : p ∣ 2 ^ d + 1) :
    p ∣ 2 ^ a + 1 := by
  obtain ⟨m, rfl⟩ := hd
  have hm : Odd m := Nat.Odd.of_mul_right ha
  rw [pow_mul]
  exact hp.trans (by simpa using Odd.nat_add_dvd_pow_add_pow (2 ^ d) 1 hm)

section
variable {a k₀ j : ℕ} {S' : Finset ℕ}
variable (hS : ∀ p ∈ S', p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
variable (hbal : (2 ^ a + 1) * (∏ p ∈ S', (1 + p)) =
  2 ^ (a + 1 - k₀) * 3 ^ j * ∏ p ∈ S', p)

lemma seed_mem {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hd : p ∣ 2 ^ a + 1) : p ∈ S' :=
  mem_S'_of_dvd Nat.prime_three hS hbal hp hp2 hp3 (dvd_mul_of_dvd_left hd _)

lemma shift_mem {p c : ℕ} (hp : p ∈ S') (hc : c.Prime) (hc2 : c ≠ 2)
    (hc3 : c ≠ 3) (hd : c ∣ 1 + p) : c ∈ S' :=
  mem_S'_of_dvd Nat.prime_three hS hbal hc hc2 hc3
    (dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem _ hp)) _)

lemma seed_shift_collision {p c : ℕ} (hp : p ∈ S') (hc : c.Prime) (hc2 : c ≠ 2)
    (hc3 : c ≠ 3) (hseed : c ∣ 2 ^ a + 1) (hshift : c ∣ 1 + p) : False :=
  not_sq_dvd_lhs Nat.prime_three hS hbal hc hc2 hc3
    (mul_dvd_mul hseed (hshift.trans (Finset.dvd_prod_of_mem _ hp)))

lemma not_twenty_seven_dvd (ha : Odd a) : ¬ 27 ∣ a := by
  intro hd
  have h19 : 19 ∈ S' := seed_mem hS hbal (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide))
  have h87211 : 87211 ∈ S' := seed_mem hS hbal (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide))
  have h21803 : 21803 ∈ S' := shift_mem hS hbal h87211 (by norm_num) (by decide)
    (by decide) (by decide)
  have h79 : 79 ∈ S' := shift_mem hS hbal h21803 (by norm_num) (by decide)
    (by decide) (by decide)
  exact (show (19 : ℕ) ≠ 79 by decide)
    (shift_dvd_inj Nat.prime_three hS hbal (c := 5) (by norm_num) (by decide)
      (by decide) h19 h79 (by decide) (by decide))

lemma not_thirty_five_dvd (ha : Odd a) : ¬ 35 ∣ a := by
  intro hd
  have h43 : 43 ∈ S' := seed_mem hS hbal (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide))
  exact seed_shift_collision hS hbal h43 (c := 11) (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide)) (by decide)

lemma not_ninety_nine_dvd (ha : Odd a) : ¬ 99 ∣ a := by
  intro hd
  have h683 : 683 ∈ S' := seed_mem hS hbal (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide))
  exact seed_shift_collision hS hbal h683 (c := 19) (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide)) (by decide)

lemma not_one_forty_three_dvd (ha : Odd a) : ¬ 143 ∣ a := by
  intro hd
  have h2731 : 2731 ∈ S' := seed_mem hS hbal (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide))
  exact seed_shift_collision hS hbal h2731 (c := 683) (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide)) (by decide)

lemma four_le_of_nine_dvd (ha : Odd a) (hd : 9 ∣ a) : 4 ≤ j := by
  have h19 : 19 ∈ S' := seed_mem hS hbal (by norm_num) (by decide) (by decide)
    (lift_seed ha hd (by decide))
  have h5 : 5 ∈ S' := shift_mem hS hbal h19 (by norm_num) (by decide)
    (by decide) (by decide)
  have hdiv : 3 ^ 4 ∣ (2 ^ a + 1) * ∏ p ∈ S', (1 + p) := by
    change 27 * 3 ∣ _
    exact mul_dvd_mul (lift_seed ha hd (by decide))
      ((show 3 ∣ 1 + 5 by decide).trans (Finset.dvd_prod_of_mem _ h5))
  rw [hbal, mul_right_comm] at hdiv
  have hcop : Nat.Coprime (3 ^ 4) (2 ^ (a + 1 - k₀) * ∏ p ∈ S', p) := by
    apply Nat.Coprime.pow_left
    apply Nat.Coprime.mul_right
    · exact Nat.Coprime.pow_right _ (by decide)
    · apply Nat.Coprime.prod_right
      intro p hp
      exact (Nat.coprime_primes Nat.prime_three (hS p hp).1).2 (hS p hp).2.2.symm
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hcop.dvd_of_dvd_mul_left hdiv)

end

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3.H1 := by
  intro h1 h2 k₀ j hk hj hpow hratio
  obtain ⟨M1, hM1⟩ := h1 k₀ j hk hj hpow hratio
  obtain ⟨M2, hM2⟩ := h2 k₀ j hk hj hpow hratio
  refine ⟨max M1 M2, ?_⟩
  intro a S' hka ha hval hsf hcard hupper hS hcompl hbal
  have h35 := not_thirty_five_dvd hS hbal ha
  have h143 := not_one_forty_three_dvd hS hbal ha
  by_cases h9 : 9 ∣ a
  · have h11 : ¬ 11 ∣ a := by
      intro h
      have hc : Nat.Coprime 9 11 := by decide
      exact not_ninety_nine_dvd hS hbal ha (hc.mul_dvd_of_dvd_of_dvd h9 h)
    exact (hM2 a S' hka ha hval hsf hcard hupper hS hcompl hbal h9
      (not_twenty_seven_dvd hS hbal ha) h11 h35 h143
      (four_le_of_nine_dvd hS hbal ha h9)).trans (le_max_right _ _)
  · exact (hM1 a S' hka ha hval hsf hcard hupper hS hcompl hbal h9 h35 h143).trans
      (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H2_R3_H1_R2
