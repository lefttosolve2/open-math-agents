import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H3.R1.H2.R3
-- Credit: @diesimones
-- H2 := ∀ D k a : ℕ, ∀ T : Finset ℕ,     Odd D → 1 ≤ a →     (∀ p ∈ T, p.Prime ∧ p ≠ 2) →     (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) = 2 ^ (a + 1 - k) * D * (∏ p ∈ T, p) →     ∀ p ∈ T, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r ∣ D ∨ r ∈ T

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H2_R3.H2 := by
  intro D k a T hD ha hT hEq p hp r hr hr3 hrp
  have hL : r ∣ (2 ^ a + 1) * (∏ p ∈ T, (1 + p)) :=
    Dvd.dvd.mul_left (hrp.trans (Finset.dvd_prod_of_mem (fun p => 1 + p) hp)) _
  rw [hEq] at hL
  rcases (Nat.Prime.dvd_mul hr).mp hL with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h' | h'
    · exfalso
      have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h')
      omega
    · exact Or.inl h'
  · right
    obtain ⟨q, hq, hrq⟩ := (Prime.dvd_finset_prod_iff hr.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hr (hT q hq).1).mp hrq
    rw [this]
    exact hq
