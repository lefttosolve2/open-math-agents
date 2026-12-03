import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H2.R2.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R3.H1.R3.H2.R2.H2.R2
-- Credit: @shtorin
-- H1 := ∀ (c a : ℕ) (S : Finset ℕ), Odd c → 5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c) →     (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) * (∏ p ∈ S, (1 + p)) =       (2 * (2 ^ a * c)) * (∏ p ∈ S, p) →     (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)).factorization 2 +       (∏ p ∈ S, (1 + p)).factorization 2 = a + 1

/-- Both products are nonzero, so `v₂` splits over their product, which the equation turns
into `2 ^ (a + 1)` times an odd number. -/
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R3_H1_R3_H2_R2_H2_R2.H1 := by
  intro c a S hc ha hS heq
  have hX : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hY : (∏ p ∈ S, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p _ => by omega
  have hodd : Odd (c * ∏ p ∈ S, p) := by
    refine hc.mul (Finset.prod_induction _ Odd (fun _ _ => Odd.mul) odd_one fun p hp => ?_)
    obtain ⟨hpp, hpd⟩ := hS p hp
    refine hpp.odd_of_ne_two ?_
    rintro rfl
    exact hpd (Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c)
  have hR : 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by ring
  rw [← Finsupp.add_apply, ← Nat.factorization_mul hX hY, heq, hR,
    Nat.factorization_mul (by positivity) (by exact hodd.pos.ne'),
    Finsupp.add_apply, Nat.Prime.factorization_pow Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hodd.not_two_dvd_nat]
  simp
