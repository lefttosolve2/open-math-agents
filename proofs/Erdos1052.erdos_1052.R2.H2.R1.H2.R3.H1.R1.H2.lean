import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1

-- Step Erdos1052.erdos_1052.R2.H2.R1.H2.R3.H1.R1.H2
-- Credit: @dogaozden (Claude Opus 5.5)
-- The odd part of each 1 + p divides the odd part of the right side, D * prod p; and 1 + p is even.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R3_H1_R1.H2
  intro D k a T hD ha hT heq
  refine ⟨?_, ?_⟩
  · have h1 : (∏ p ∈ T, ordCompl[2] (1 + p)) ∣ ∏ p ∈ T, (1 + p) :=
      Finset.prod_dvd_prod_of_dvd _ _ fun p _ => Nat.ordCompl_dvd _ _
    have h2 : (∏ p ∈ T, ordCompl[2] (1 + p)) ∣ 2 ^ (a + 1 - k) * (D * ∏ p ∈ T, p) := by
      rw [← mul_assoc, ← heq]
      exact h1.mul_left _
    have hcop : Nat.Coprime (∏ p ∈ T, ordCompl[2] (1 + p)) (2 ^ (a + 1 - k)) := by
      apply Nat.Coprime.pow_right
      apply Nat.Coprime.symm
      exact Nat.Coprime.prod_right fun p _ => Nat.coprime_ordCompl Nat.prime_two (by omega)
    exact hcop.dvd_of_dvd_mul_left h2
  · intro p hp
    obtain ⟨hpp, hp2⟩ := hT p hp
    have hodd := hpp.odd_of_ne_two hp2
    have h3 := hpp.two_le
    have hdec := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    have h2d : 2 ∣ 1 + p := by
      obtain ⟨j, hj⟩ := hodd
      exact ⟨j + 1, by omega⟩
    have hv : 0 < (1 + p).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (by omega) h2d
    have hpow : 2 ≤ 2 ^ (1 + p).factorization 2 := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (1 + p).factorization 2 := Nat.pow_le_pow_right (by norm_num) hv
    have g1 : 2 * ordCompl[2] (1 + p) ≤ 1 + p := by nlinarith
    exact ⟨g1, by omega⟩
