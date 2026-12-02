import OMAReductions.R_Green66_green_66_R2

-- Step Green66.green_66.R2.H1: hypothesis H1 of reduction Green66.green_66.R2
-- Credit: @ryanchard

open Filter

theorem OMA.solution : OMA.R_Green66_green_66_R2.H1 := by
  rintro ⟨M₀, hM₀⟩
  filter_upwards [eventually_ge_atTop (M₀ : ℝ), eventually_ge_atTop (0 : ℝ)] with X hX hX0
  set M := ⌊X⌋₊ with hMdef
  have hMX : (M : ℝ) ≤ X := Nat.floor_le hX0
  have hXM : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
  have hM₀M : M₀ ≤ M := Nat.le_floor hX
  obtain ⟨n, hnM, hsq, hineq⟩ := hM₀ M hM₀M
  refine ⟨n, hsq, ?_, ?_⟩
  · have hd : ((M + 1 - n : ℕ) : ℝ) = (M : ℝ) + 1 - n := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h1 : ((10 * (M + 1 - n : ℕ) : ℕ) : ℝ) ^ (4 : ℕ) ≤ X := by
      have : ((10 ^ 4 * (M + 1 - n) ^ 4 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hineq
      have e : ((10 * (M + 1 - n : ℕ) : ℕ) : ℝ) ^ (4 : ℕ) =
          ((10 ^ 4 * (M + 1 - n) ^ 4 : ℕ) : ℝ) := by
        push_cast; ring
      rw [e]; linarith
    have hnn : (0 : ℝ) ≤ ((10 * (M + 1 - n : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    have h2 : ((10 * (M + 1 - n : ℕ) : ℕ) : ℝ) ≤ X ^ (1 / 4 : ℝ) := by
      have h3 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnn] at h3
      norm_num at h3 ⊢
      exact h3
    have e2 : ((10 * (M + 1 - n : ℕ) : ℕ) : ℝ) = 10 * ((M : ℝ) + 1 - n) := by
      rw [Nat.cast_mul, hd]; norm_num
    rw [e2] at h2
    linarith
  · have : (n : ℝ) ≤ M := by exact_mod_cast hnM
    linarith
