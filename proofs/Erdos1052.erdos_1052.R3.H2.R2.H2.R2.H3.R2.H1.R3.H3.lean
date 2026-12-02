import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3

-- Step Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R2.H3.R2.H1.R3
-- Credit: @Stewasev
-- H3 := ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 → 3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R2_H3_R2_H1_R3.H3 := by
  intro a p r ha hp hr hne hdvd
  have hNpos : 0 < 2 ^ a + 1 := Nat.succ_pos _
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd hNpos hdvd
  have hodd : ¬ 2 ∣ 2 ^ a + 1 := by
    have hmod : (2 ^ a + 1) % 2 = 1 := by
      have ha0 : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha
      rw [Nat.add_mod, Nat.pow_mod]
      have : 2 % 2 = 0 := by norm_num
      rw [this, zero_pow ha0]
      norm_num
    intro h
    have := Nat.mod_eq_zero_of_dvd h
    omega
  have hpne2 : p ≠ 2 := fun h => hodd (dvd_trans (h ▸ dvd_mul_right 2 r) hdvd)
  have hrne2 : r ≠ 2 := fun h => hodd (dvd_trans (h ▸ dvd_mul_left 2 p) hdvd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  refine ⟨le_min hp3 hr3, ?_⟩
  rcases le_total p r with hpr | hrp
  · have hmin : min p r = p := min_eq_left hpr
    rw [hmin]
    have hlt : p < r := lt_of_le_of_ne hpr hne
    have hmul : p * (p + 1) ≤ p * r := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hlt)
    have : p ^ 2 + p ≤ 2 ^ a + 1 := by
      calc
        p ^ 2 + p = p * (p + 1) := by ring
        _ ≤ p * r := hmul
        _ ≤ 2 ^ a + 1 := hle
    have : 1 ≤ p := hp.one_le
    omega
  · have hmin : min p r = r := min_eq_right hrp
    rw [hmin]
    have hlt : r < p := lt_of_le_of_ne hrp hne.symm
    have hmul : r * (r + 1) ≤ r * p := Nat.mul_le_mul_left r (Nat.succ_le_of_lt hlt)
    have : r ^ 2 + r ≤ 2 ^ a + 1 := by
      calc
        r ^ 2 + r = r * (r + 1) := by ring
        _ ≤ r * p := hmul
        _ ≤ 2 ^ a + 1 := by simpa [mul_comm] using hle
    have : 1 ≤ r := hr.one_le
    omega
