import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H1_R2_H2_R1.H1 := by
  rintro q a hq hq3 ⟨k, hk⟩ hd
  have : Fact q.Prime := ⟨hq⟩
  have h0 : (2 : ZMod q) ^ a + 1 = 0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (2 ^ a + 1) q).2 hd
  have hsq : IsSquare (-2 : ZMod q) := ⟨2 ^ (k + 1), by
    rw [← pow_add, show k + 1 + (k + 1) = a + 1 by omega, pow_succ, eq_neg_of_add_eq_zero_left h0]; ring⟩
  have hv (j : ℕ) (h1 : 2 ^ j ∣ 1 + q) (h2 : ¬ 2 ^ (j + 1) ∣ 1 + q) : (1 + q).factorization 2 = j := by
    have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1 + q ≠ 0)).1 h1
    have : ¬ j + 1 ≤ (1 + q).factorization 2 := fun h => h2 ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).2 h)
    omega
  have h23 : ∀ m, m % 3 = 2 → ∃ w, w.Prime ∧ w % 3 = 2 ∧ w ∣ m := fun m =>
    Nat.strong_induction_on m fun m ih hm => by
      have hp := Nat.minFac_prime (by omega : m ≠ 1)
      obtain ⟨c, hc⟩ := Nat.minFac_dvd m
      have hmod : m % 3 = (m.minFac % 3 * (c % 3)) % 3 := by conv_lhs => rw [hc, Nat.mul_mod]
      rcases (by omega : m.minFac % 3 = 0 ∨ m.minFac % 3 = 1 ∨ m.minFac % 3 = 2) with h0 | h1 | h2
      · simp [h0] at hmod; omega
      · obtain ⟨w, hw, hw3, hwd⟩ := ih c (by have := Nat.mul_le_mul_right c hp.two_le; omega)
          (by rw [h1, one_mul, Nat.mod_mod] at hmod; omega)
        exact ⟨w, hw, hw3, hc ▸ hwd.mul_left _⟩
      · exact ⟨m.minFac, hp, h2, ⟨c, hc⟩⟩
  refine ⟨(ZMod.exists_sq_eq_neg_two_iff (by omega)).1 hsq,
    fun h1 => hv 1 (by omega) (by omega),
    fun h3 => hv 2 (by omega) (by omega),
    fun h24 => ?_⟩
  obtain ⟨w, hw, hw3, hwd⟩ := h23 ((1 + q) / 4) (by omega)
  exact ⟨w, hw, by rintro rfl; omega, hw3, by rwa [hv 2 (by omega) (by omega)]⟩
