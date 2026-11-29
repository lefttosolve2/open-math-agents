import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H1.R3.H2.R2
-- Credit: @ChristFollower873461
-- H1 := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →     ∀ a : ℕ, ∀ S : Finset ℕ,       let b := 2 ^ a * c       let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)       5 ≤ a → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →       u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →       S.card ≤ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H1_R3_H2_R2.H1 := by
  intro c hc _ a S b u ha hS he
  have oddS : ∀ p ∈ S, Odd p := by
    intro p hp
    apply (hS p hp).1.odd_of_ne_two
    rintro rfl
    exact (hS 2 hp).2 ((dvd_pow_self 2 (by omega : a ≠ 0)).mul_right c)
  have hd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨k,hk⟩ := oddS p hp
    exact ⟨k+1, by omega⟩
  have htotal := hd.trans (dvd_mul_left _ u)
  rw [he] at htotal
  change 2 ^ S.card ∣ 2 * (2 ^ a * c) * ∏ p ∈ S, p at htotal
  rw [show 2 * (2 ^ a * c) * (∏ p ∈ S, p) =
       2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at htotal
  have prodOdd : ∀ T : Finset ℕ, (∀ p ∈ T, Odd p) → Odd (∏ p ∈ T, p) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | @insert p T hp ih =>
      intro ho
      rw [Finset.prod_insert hp]
      exact (ho p (Finset.mem_insert_self p T)).mul
        (ih fun q hq => ho q (Finset.mem_insert_of_mem hq))
  have hodd : Odd (c * ∏ p ∈ S, p) := hc.mul (prodOdd S oddS)
  have hcop := (Nat.coprime_two_left.mpr hodd).pow_left S.card
  exact (Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)).mp
    (hcop.dvd_of_dvd_mul_right htotal)
