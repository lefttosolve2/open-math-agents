import OMAReductions.R_Erdos1087_erdos_1087_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1087_erdos_1087_R1_H2_R1.H1 := by
  intro h
  intro ε hε0 hε2
  obtain ⟨m, hmgt⟩ : ∃ m : ℕ, (1 / ε : ℝ) < (m : ℝ) := exists_nat_gt _
  have h2lt : (2:ℝ) < 1 / ε := by field_simp; linarith
  have hm3 : 3 ≤ m := by
    have : (2:ℝ) < (m:ℝ) := lt_trans h2lt hmgt
    exact_mod_cast this
  have hm0 : (0:ℝ) < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have hmε : 1 / (m:ℝ) ≤ ε := by
    rw [div_le_iff₀ hm0]
    have h1 : (1:ℝ) < ε * (m:ℝ) := by
      have h2 := mul_lt_mul_of_pos_left hmgt hε0
      field_simp at h2
      linarith
    linarith
  obtain ⟨C, N, hC1, hC⟩ := h m hm3
  have hC0 : (0:ℝ) ≤ C := Nat.cast_nonneg C
  have hexp : ((3:ℝ) + 1 / (m:ℝ)) * (m:ℝ) = (3:ℝ) * (m:ℝ) + 1 := by field_simp
  have ecast : (((3 * m + 1 : ℕ) : ℝ)) = (3:ℝ) * (m:ℝ) + 1 := by push_cast; ring
  refine Asymptotics.IsBigO.of_bound (C : ℝ) ?_
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1] with n hN hN1
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hN1
  have hY : (0:ℝ) ≤ (n:ℝ) ^ ((3:ℝ) + 1 / (m:ℝ)) := Real.rpow_nonneg hn0 _
  have key : (Erdos1087.f n : ℝ) ≤ (C:ℝ) * (n:ℝ) ^ ((3:ℝ) + 1 / (m:ℝ)) := by
    have hYm : ((n:ℝ) ^ ((3:ℝ) + 1 / (m:ℝ))) ^ ((m:ℝ)) = (n:ℝ) ^ (((3 * m + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_mul hn0, hexp, ecast]
    have hCm : (C:ℝ) ≤ (C:ℝ) ^ ((m:ℝ)) := by
      rcases lt_or_eq_of_le hC1 with hClt | hCeq
      · have hCltr : (1:ℝ) < (C:ℝ) := by exact_mod_cast hClt
        have h1m : (1:ℝ) ≤ (m:ℝ) := le_trans (b := (3:ℝ)) (by norm_num) (by exact_mod_cast hm3)
        exact le_trans (Real.rpow_one C).symm.le ((Real.rpow_le_rpow_left_iff hCltr).mpr h1m)
      · have hC1' : C = 1 := hCeq.symm
        subst hC1'
        simp
    have hyp : ((Erdos1087.f n : ℝ)) ^ ((m:ℝ))
        ≤ ((C:ℝ) * (n:ℝ) ^ ((3:ℝ) + 1 / (m:ℝ))) ^ ((m:ℝ)) := by
      have e1 : ((Erdos1087.f n : ℝ)) ^ ((m:ℝ)) = (((Erdos1087.f n) ^ m : ℕ) : ℝ) := by
        rw [Real.rpow_natCast, Nat.cast_pow]
      have e2 : ((C:ℝ) * (n:ℝ) ^ ((3:ℝ) + 1 / (m:ℝ))) ^ ((m:ℝ))
          = (C:ℝ) ^ ((m:ℝ)) * (n:ℝ) ^ (((3 * m + 1 : ℕ) : ℝ)) := by
        rw [Real.mul_rpow hC0 hY, hYm]
      rw [e1, e2]
      have ec : ((Erdos1087.f n ^ m : ℕ) : ℝ) ≤ ((C * n ^ (3 * m + 1) : ℕ) : ℝ) := by
        exact_mod_cast hC n hN
      have ec2 : (((C * n ^ (3 * m + 1) : ℕ) : ℝ))
          = (C:ℝ) * (((n ^ (3 * m + 1) : ℕ) : ℝ)) := Nat.cast_mul _ _
      have en : (((n ^ (3 * m + 1) : ℕ) : ℝ)) = (n:ℝ) ^ (((3 * m + 1 : ℕ) : ℝ)) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
      calc ((Erdos1087.f n ^ m : ℕ) : ℝ) ≤ ((C * n ^ (3 * m + 1) : ℕ) : ℝ) := ec
        _ = (C:ℝ) * (n:ℝ) ^ (((3 * m + 1 : ℕ) : ℝ)) := by rw [ec2, en]
        _ ≤ (C:ℝ) ^ ((m:ℝ)) * (n:ℝ) ^ (((3 * m + 1 : ℕ) : ℝ)) := by
              exact mul_le_mul_of_nonneg_right hCm (Real.rpow_nonneg hn0 _)
    exact (Real.rpow_le_rpow_iff (by positivity) (by positivity) hm0).mp hyp
  have hYle : (n:ℝ) ^ ((3:ℝ) + 1 / (m:ℝ)) ≤ (n:ℝ) ^ ((3:ℝ) + ε) := by
    rcases lt_or_eq_of_le hn1 with hnlt | hneq
    · exact (Real.rpow_le_rpow_left_iff hnlt).2 (by linarith)
    · rw [show (n:ℝ) = 1 from hneq.symm]
      simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (Erdos1087.f n)),
    abs_of_nonneg (Real.rpow_nonneg hn0 ((3:ℝ) + ε))]
  refine le_trans key ?_
  refine mul_le_mul_of_nonneg_left ?_ hC0
  exact hYle
