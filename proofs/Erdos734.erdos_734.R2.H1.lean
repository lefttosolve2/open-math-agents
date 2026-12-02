import OMAReductions.R_Erdos734_erdos_734_R2

open Filter

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨Real.sqrt C + 1, by positivity, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨H, h1, h2, h3⟩ := hn
  refine ⟨H, h1, h2, fun t => ?_⟩
  have h := h3 t
  have hr : ((({e ∈ H | e.card = t}.card : ℕ) : ℝ)) ^ 2 ≤ (C : ℝ) * n := by exact_mod_cast h
  have hs : (({e ∈ H | e.card = t}.card : ℕ) : ℝ) ≤ Real.sqrt C * Real.sqrt n := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg C)]
    exact Real.le_sqrt_of_sq_le hr
  have hn0 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  nlinarith
