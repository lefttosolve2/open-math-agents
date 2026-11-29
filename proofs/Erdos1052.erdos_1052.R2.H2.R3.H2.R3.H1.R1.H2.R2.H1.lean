import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H2.R2
-- Credit: @ChristFollower873461
-- H1 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2 ^ a * c       let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)       5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →       u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →       S.card ≤ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R2.H1 := by
  classical
  intro c hc _ a S b u ha hs hbal
  have oddS : ∀ p ∈ S, Odd p := by
    intro p hp
    apply (hs p hp).1.odd_of_ne_two
    rintro rfl
    exact (hs 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega : a ≠ 0)) c)
  have shifts : 2 ^ S.card ∣ ∏ p ∈ S, (1+p) := by
    have h : (∏ _ ∈ S, (2:ℕ)) ∣ ∏ p ∈ S, (1+p) := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p hp
      obtain ⟨k,hk⟩ := oddS p hp
      exact ⟨k+1, by omega⟩
    simpa using h
  have oddPart : Odd (c * ∏ p ∈ S, p) :=
    hc.mul (Finset.prod_induction _ (fun x => Odd x) (fun _ _ hx hy => hx.mul hy) odd_one oddS)
  have h : 2 ^ S.card ∣ 2 ^ (a+1) * (c * ∏ p ∈ S, p) := by
    have eqn : 2 ^ (a+1) * (c * ∏ p ∈ S, p) = 2 * b * ∏ p ∈ S, p := by
      dsimp [b]; rw [pow_succ]; ring
    rw [eqn, ← hbal]
    exact dvd_mul_of_dvd_right shifts _
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (((Nat.coprime_two_left.mpr oddPart).pow_left _).dvd_of_dvd_mul_right h)
