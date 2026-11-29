import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R1.H2.R2
-- Credit: @ChristFollower873461
-- H1 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2 ^ a * c       let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)       5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →       u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →       S.card ≤ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  intro c hc _ a S b u ha hs hb
  have heven : 2 ∣ b := (dvd_pow_self 2 (by omega : a ≠ 0)).trans (dvd_mul_right _ _)
  have oddS : ∀ p ∈ S, Odd p := by
    intro p hp
    exact (hs p hp).1.odd_of_ne_two (fun h => (hs p hp).2 (h ▸ heven))
  have hpow : 2 ^ S.card ∣ ∏ p ∈ S, (1+p) := by
    simpa using Finset.prod_dvd_prod_of_dvd (fun _ => (2 : ℕ)) (fun p => 1+p)
      (s := S) (fun p hp => by obtain ⟨k,hk⟩ := oddS p hp; omega)
  have htotal := hpow.mul_left u
  rw [hb] at htotal
  have cop := (Nat.coprime_two_left.mpr hc).mul_right
    (Nat.coprime_prod_right_iff.mpr fun p hp => Nat.coprime_two_left.mpr (oddS p hp))
  have hd : 2 ^ S.card ∣ 2 ^ (a+1) := (cop.pow_left _).dvd_of_dvd_mul_right (by
    simpa [b, pow_succ, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc] using htotal)
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp hd

