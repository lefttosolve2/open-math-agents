import OMAReductions.R_Erdos734_erdos_734_R2

open Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos734_erdos_734_R2.H1 := by
  rintro ⟨C, h⟩
  refine ⟨Real.sqrt (C : ℝ) + 1, by positivity, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨H, hPBD, hlt, hcount⟩ := hn
  refine ⟨H, hPBD, hlt, fun t => ?_⟩
  have hnat : (({e ∈ H | e.card = t}.card ^ 2 : ℕ) : ℝ) ≤ ((C * n : ℕ) : ℝ) := by
    exact_mod_cast hcount t
  push_cast at hnat
  have hsq : ({e ∈ H | e.card = t}.card : ℝ) ≤ Real.sqrt ((C : ℝ) * (n : ℝ)) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg _)]
    exact Real.sqrt_le_sqrt hnat
  rw [Real.sqrt_mul (Nat.cast_nonneg C)] at hsq
  have h1 : Real.sqrt (C : ℝ) * Real.sqrt (n : ℝ) ≤ (Real.sqrt (C : ℝ) + 1) * Real.sqrt (n : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  exact le_trans hsq h1
