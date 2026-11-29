import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R3
-- Credit: @tjbanks
-- H2 := ∀ q e a : ℕ, ∀ S : Finset ℕ,     q.Prime → q ≠ 2 → 1 ≤ a →     (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →     (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =       2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →     ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = q ∨ r ∈ S

open scoped BigOperators

theorem oma_shift_support : ∀ q e a : ℕ, ∀ S : Finset ℕ,
    q.Prime → q ≠ 2 → 1 ≤ a →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) →
    (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
      2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) →
    ∀ p ∈ S, ∀ r : ℕ, r.Prime → 3 ≤ r → r ∣ 1 + p → r = q ∨ r ∈ S := by
  intro q e a S hq hq2 ha hS heq p hp r hr h3 hrd
  have hdvd : r ∣ 2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p) := by
    rw [← heq]
    exact dvd_trans (dvd_trans hrd (Finset.dvd_prod_of_mem _ hp)) (Dvd.intro_left _ rfl)
  rcases (Nat.Prime.dvd_mul hr).mp hdvd with h | h
  · rcases (Nat.Prime.dvd_mul hr).mp h with h | h
    · have h2 := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)
      omega
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))
  · obtain ⟨s, hs, hrs⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp h
    have := (Nat.prime_dvd_prime_iff_eq hr (hS s hs).1).mp hrs
    exact Or.inr (this ▸ hs)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R3.H2 :=
  oma_shift_support
