import OMAReductions.R_oeis_a014201_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a014201_R1_H2_R1.H1 := by
  intro h ε hε0 hεq
  obtain ⟨k, hk1, hkε⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 / (k:ℝ) ≤ ε := by
    have h4 : (4:ℝ) < 1 / ε := by field_simp; linarith
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have h1k : (1:ℝ) < (k:ℝ) := lt_trans (by norm_num) (lt_trans h4 hk)
    have hk1 : 1 ≤ k := by rw [← Nat.cast_one] at h1k; exact le_of_lt (Nat.cast_lt.mp h1k)
    refine ⟨k, hk1, ?_⟩
    have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
    rw [div_le_iff₀ hk0]
    have h3 := mul_lt_mul_of_pos_left hk hε0
    rw [one_div, mul_inv_cancel₀ hε0.ne'] at h3
    linarith
  obtain ⟨N, hN⟩ := h k hk1
  have hk0 : (0:ℝ) < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by omega)
  have h4k0 : (0:ℝ) < ((4 * k : ℕ) : ℝ) := by positivity
  refine Asymptotics.IsBigO.of_bound 1 ?_
  filter_upwards [Filter.eventually_ge_atTop N, Filter.eventually_ge_atTop 1] with n hN1 hn1
  have hn0 : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg n
  have hn1 : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn1
  have hcast : |((OMA.S_oeis_a014201.a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * (n:ℝ))|
        ^ (((4 * k : ℕ) : ℝ)) ≤ (n:ℝ) ^ (((k + 4 : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact_mod_cast hN n hN1
  have hexp : ((1:ℝ)/4 + 1/(k:ℝ)) * ((4*k:ℕ) : ℝ) = ((k + 4 : ℕ) : ℝ) := by
    push_cast
    field_simp
  have hY : (n:ℝ) ^ (((k + 4 : ℕ) : ℝ))
      = ((n:ℝ) ^ ((1:ℝ)/4 + 1/(k:ℝ))) ^ (((4*k:ℕ) : ℝ)) := by
    rw [← Real.rpow_mul hn0, hexp]
  have hroot : |((OMA.S_oeis_a014201.a n : ℝ) - 2 * (Real.pi / Real.sqrt 3) * (n:ℝ))|
        ≤ (n:ℝ) ^ ((1:ℝ)/4 + 1/(k:ℝ)) := by
    rw [hY] at hcast
    exact (Real.rpow_le_rpow_iff (abs_nonneg _) (Real.rpow_nonneg hn0 _) h4k0).mp hcast
  have hYle : (n:ℝ) ^ ((1:ℝ)/4 + 1/(k:ℝ)) ≤ (n:ℝ) ^ ((1:ℝ)/4 + ε) := by
    rcases lt_or_eq_of_le hn1 with hnlt | hneq
    · exact (Real.rpow_le_rpow_left_iff hnlt).2 (by linarith)
    · rw [show (n:ℝ) = 1 from hneq.symm]
      simp
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
    abs_of_nonneg (Real.rpow_nonneg hn0 _)]
  exact le_trans hroot hYle
