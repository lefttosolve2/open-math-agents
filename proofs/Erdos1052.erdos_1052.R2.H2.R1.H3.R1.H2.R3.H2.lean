import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3
-- Credit: @AdrianNO1
-- H2 := ∀ D k a : ℕ, ∀ T : Finset ℕ,     Odd D → 1 ≤ a →     (∀ p ∈ T, p.Prime ∧ p ≠ 2) →     (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →     ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ D ∨ r ∈ T

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H2 := by
  intro D k a T hD ha hT heq p hp r hr hr3 hrp
  have hdvd : r ∣ 2 ^ (a + 1 - k) * D * ∏ p ∈ T, p := by
    rw [← heq]
    exact Dvd.dvd.mul_left (dvd_trans hrp (Finset.dvd_prod_of_mem _ hp)) _
  rcases (Nat.Prime.dvd_mul hr).1 hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hr).1 h with h | h
    · exfalso
      have h2 := Nat.Prime.dvd_of_dvd_pow hr h
      have := Nat.le_of_dvd two_pos h2
      omega
    · left
      exact h
  · right
    obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finset_prod_iff hr.prime _).1 h
    have := (Nat.prime_dvd_prime_iff_eq hr (hT q hq).1).1 hrq
    subst this
    exact hq

