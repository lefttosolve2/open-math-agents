import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R2.H2.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H2 := ∀ p : ℕ, p.Prime → 5 ≤ p →     (p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11) ∧       ((p % 12 = 7 ∨ p % 12 = 11) → 4 ∣ 1 + p) ∧       ((p % 12 = 5 ∨ p % 12 = 11) → 6 ∣ 1 + p)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R2_H2_R1.H2
  intro p hp h5
  have h2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : p % 3 ≠ 0 := by
    intro h
    have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this
    omega
  refine ⟨by omega, fun h => by omega, fun h => by omega⟩
