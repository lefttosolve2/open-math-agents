import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1

theorem OMA.solution :
    OMA.R_PollocksConjecture_pollock_tetrahedral_salzer_levine_R1_H2_R1.H1 := by
  intro hcore N hN
  by_contra hgt
  push_neg at hgt
  obtain ⟨a, b, c, d, _, _, _, heq⟩ := hcore N hgt
  have htet : ∀ x : ℕ, 6 * PollocksConjecture.tetrahedral x = x * (x + 1) * (x + 2) := by
    intro x
    unfold PollocksConjecture.tetrahedral
    have h6 : 6 ∣ x * (x + 1) * (x + 2) := by
      have h2 : 2 ∣ x * (x + 1) := Nat.even_mul_succ_self x |>.two_dvd
      have h3 : 3 ∣ x * (x + 1) * (x + 2) := by
        have hmod : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
        rcases hmod with h | h | h
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
        · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
      exact (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd (dvd_mul_of_dvd_left h2 _) h3
    rw [mul_comm]
    exact Nat.div_mul_cancel h6
  have hsum : N = ∑ i : Fin 4, PollocksConjecture.tetrahedral (![a, b, c, d] i) := by
    apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6)
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_add, mul_add, mul_add, htet, htet, htet, htet]
    exact heq.symm
  exact hN ![a, b, c, d] hsum
