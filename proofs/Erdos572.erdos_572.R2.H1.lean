import OMAReductions.R_Erdos572_erdos_572_R2

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R2.H1 := by
  intro h k hk
  obtain ⟨C, N, hC, hN⟩ := h k hk
  have hCR : (0:ℝ) < C := by exact_mod_cast hC
  have hk0 : k ≠ 0 := by omega
  refine ⟨1 / (C:ℝ), by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨N, fun n hn => ?_⟩
  set e := SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k))
  have h1 : ((n:ℝ)) ^ (k + 1) ≤ ((C:ℝ) * (e:ℝ)) ^ k := by
    rw [mul_pow]; exact_mod_cast hN n hn
  have hx : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hexp : (1 + 1 / (k:ℝ)) = ((k + 1 : ℕ) : ℝ) * (k:ℝ)⁻¹ := by
    push_cast
    field_simp
  have h2 : (n:ℝ) ^ (1 + 1 / (k:ℝ)) ≤ (C:ℝ) * e := by
    rw [hexp, Real.rpow_mul hx, Real.rpow_natCast]
    calc ((n:ℝ) ^ (k + 1)) ^ (k:ℝ)⁻¹ ≤ (((C:ℝ) * (e:ℝ)) ^ k) ^ (k:ℝ)⁻¹ :=
          Real.rpow_le_rpow (by positivity) h1 (by positivity)
      _ = (C:ℝ) * e := Real.pow_rpow_inv_natCast (by positivity) hk0
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hCR]
  linarith
