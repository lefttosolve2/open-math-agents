import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H2.R1.H1.R3
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H3 := ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H3 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H2_R1_H1_R3.H3
  intro a p r ha hp hr hpr hd
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    rw [Nat.dvd_add_right (dvd_pow_self 2 (by omega))]; decide
  have hp2 : p ≠ 2 := fun h => by subst h; exact hodd ((dvd_mul_right 2 r).trans hd)
  have hr2 : r ≠ 2 := fun h => by subst h; exact hodd ((dvd_mul_left 2 p).trans hd)
  have hp3 := hp.two_le; have hr3 := hr.two_le
  have hle := Nat.le_of_dvd (by positivity) hd
  refine ⟨by omega, ?_⟩
  rcases le_or_gt p r with h | h
  · rw [min_eq_left h]
    have : p < r := lt_of_le_of_ne h hpr
    nlinarith
  · rw [min_eq_right h.le]
    nlinarith
