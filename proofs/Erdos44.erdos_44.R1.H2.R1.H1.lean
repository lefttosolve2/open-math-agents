import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P h δ hδ L
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hδ
  let m : ℕ := j + 1
  have hm : 1 ≤ m := Nat.succ_pos j
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hd : 1 / (m : ℝ) < δ := by simpa [m] using hj
  obtain ⟨M, hM, S, hS, hp⟩ := h m hm L
  refine ⟨M, hM, S, hS, ?_⟩
  have hpR : ((m : ℝ) - 1)^2 * (M : ℝ) ≤ ((m : ℝ) * (S.card : ℝ))^2 := by
    have hcast : (((m - 1 : ℕ) : ℝ))^2 * (M : ℝ) ≤ ((m : ℝ) * (S.card : ℝ))^2 := by
      exact_mod_cast hp
    simpa [Nat.cast_sub hm] using hcast
  have hroot : ((m : ℝ) - 1) * Real.sqrt M ≤ (m : ℝ) * (S.card : ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rwa [mul_pow, Real.sq_sqrt (by positivity)]
  have hmδ : 1 < δ * (m : ℝ) := (div_lt_iff₀ hmR).1 hd
  have hcoeff : (m : ℝ) * (1 - δ) ≤ (m : ℝ) - 1 := by nlinarith only [hmδ]
  apply le_of_mul_le_mul_left _ hmR
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcoeff (Real.sqrt_nonneg _)).trans hroot
