import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R1.H2.R1.H2.R3
-- Credit: @perturbedmuffin
-- H3 := ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1

/-! `2 ^ a + 1` is odd for `a ≥ 1`, so both primes are odd, hence at least `3`.
Two distinct primes give `(min p r) ^ 2 < p * r ≤ 2 ^ a + 1`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R1_H2_R1_H2_R3.H3 := by
  intro a p r ha hp hr hpr hdvd
  have hpos : 0 < 2 ^ a + 1 := Nat.succ_pos _
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    intro h
    have h2 : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    have h3 : 2 ∣ 1 := (Nat.dvd_add_right h2).mp h
    omega
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hodd (dvd_trans (dvd_mul_right 2 r) hdvd)
  have hr2 : r ≠ 2 := by
    rintro rfl
    exact hodd (dvd_trans (dvd_mul_left 2 p) hdvd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd hpos hdvd
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases lt_or_gt_of_ne hpr with h | h
  · rw [min_eq_left h.le]
    have h1 : p * p < p * r := Nat.mul_lt_mul_of_pos_left h (by omega)
    calc p ^ 2 = p * p := sq p
      _ < p * r := h1
      _ ≤ 2 ^ a + 1 := hle
  · rw [min_eq_right h.le]
    have h1 : r * r < p * r := Nat.mul_lt_mul_of_pos_right h (by omega)
    calc r ^ 2 = r * r := sq r
      _ < p * r := h1
      _ ≤ 2 ^ a + 1 := hle
