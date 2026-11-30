import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1

namespace A5HalfRank

theorem key (a b : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ H ≥ N,
      ((k : ℤ) + 1) * |2 * ((a H : ℕ) : ℤ) - 1 * ((b H : ℕ) : ℤ)| < 2 * ((b H : ℕ) : ℤ)) :
    Filter.Tendsto (fun H : ℕ => ((a H : ℝ) / (b H : ℝ))) Filter.atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun H hH => ?_⟩
  have h1 := hN H hH
  have h2 : ((k:ℝ) + 1) * |2 * (a H : ℝ) - 1 * (b H : ℝ)| < 2 * (b H : ℝ) := by exact_mod_cast h1
  have habs := abs_nonneg (2 * (a H : ℝ) - 1 * (b H : ℝ))
  have hk0 : (0:ℝ) < (k:ℝ) + 1 := by positivity
  have hb : (0:ℝ) < (b H : ℝ) := by nlinarith
  have hk' : 1 < ε * ((k:ℝ) + 1) := by rwa [div_lt_iff₀ hk0] at hk
  rw [Real.dist_eq]
  have e : (a H : ℝ) / (b H : ℝ) - 1 / 2 = (2 * (a H : ℝ) - 1 * (b H : ℝ)) / (2 * (b H : ℝ)) := by
    field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 * (b H : ℝ)), div_lt_iff₀ (by positivity)]
  nlinarith

end A5HalfRank

theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_half_rank_zero_and_half_rank_one_R1.H1 := by
  intro h r hr
  exact A5HalfRank.key _ _ (h r hr)
