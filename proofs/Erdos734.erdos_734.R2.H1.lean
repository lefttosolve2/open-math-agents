import OMAReductions.R_Erdos734_erdos_734_R2

-- Step Erdos734.erdos_734.R2.H1
/-! Take `C' = √C + 1`: from `c² ≤ C n` we get `c ≤ √(C n) = √C √n ≤ (√C + 1) √n`. -/

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, hC⟩
  have aux : ∀ c n : ℕ, c ^ 2 ≤ C * n → (c : ℝ) ≤ (Real.sqrt C + 1) * Real.sqrt n := by
    intro c n hc
    have hsq : (c : ℝ) ^ 2 ≤ (C : ℝ) * n := by exact_mod_cast hc
    have hle : (c : ℝ) ≤ Real.sqrt ((C : ℝ) * n) :=
      le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)
    rw [Real.sqrt_mul (by positivity)] at hle
    have : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    nlinarith
  refine ⟨Real.sqrt C + 1, by positivity, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨H, h1, h2, h3⟩ := hn
  exact ⟨H, h1, h2, fun t => aux _ n (h3 t)⟩
