import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H2_R1_H1_R1_H2_R1.H3 := by
  rintro k n hn ⟨q, rfl⟩
  have hq : q ≠ 0 := by
    rintro rfl
    simp at hn
  obtain ⟨i, u, hu, hqu⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq 2 (by decide)
  have hu0 : u ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  obtain ⟨j, m, hm, hum⟩ := Nat.exists_eq_pow_mul_and_not_dvd hu0 3 (by decide)
  have htwo : ¬ 2 ∣ m := fun h => hu (hum ▸ dvd_mul_of_dvd_right h _)
  refine ⟨k + i, k + j, m, by omega, by omega, ?_, ?_, ?_⟩
  · exact Nat.pos_of_ne_zero (fun h => hm (h ▸ dvd_zero _))
  · change Nat.Coprime m (2 * 3)
    exact Nat.coprime_mul_iff_right.mpr
      ⟨(Nat.prime_two.coprime_iff_not_dvd.mpr htwo).symm,
       (Nat.prime_three.coprime_iff_not_dvd.mpr hm).symm⟩
  · rw [hqu, hum, show (6 : ℕ) = 2 * 3 by decide, mul_pow, pow_add, pow_add]
    ring
