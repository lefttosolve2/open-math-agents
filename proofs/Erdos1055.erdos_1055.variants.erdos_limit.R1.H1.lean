import OMAReductions.R_Erdos1055_erdos_1055_variants_erdos_limit_R1

/-!
Proof of `H1` for `Erdos1055.erdos_1055.variants.erdos_limit.R1`.
-/

open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos1055_erdos_1055_variants_erdos_limit_R1.H1 := by
  intro h
  rw [Filter.tendsto_atTop]
  intro M
  by_cases hM : 0 < M
  · filter_upwards [h M hM] with r hr
    have hspec : (Erdos1055.p r).Prime ∧ Erdos1055.IsOfClass r (Erdos1055.p r) :=
      Nat.find_spec (Erdos1055.exists_p r)
    have hpr : M ^ (r : ℕ) ≤ (Erdos1055.p r : ℝ) := hr (Erdos1055.p r) hspec.1 hspec.2
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
    have hr_inv : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
    calc
      M = M ^ (1 : ℝ) := (Real.rpow_one M).symm
      _ = M ^ (((r : ℕ) : ℝ) * (1 / (r : ℝ))) := by rw [mul_one_div_cancel hr_pos.ne']
      _ = (M ^ (r : ℕ)) ^ (1 / (r : ℝ)) := by
          rw [← Real.rpow_natCast M (r : ℕ), ← Real.rpow_mul hM.le]
      _ ≤ (Erdos1055.p r : ℝ) ^ (1 / r : ℝ) := Real.rpow_le_rpow (by positivity) hpr hr_inv
  · filter_upwards with r
    have hnonneg : (0 : ℝ) ≤ (Erdos1055.p r : ℝ) ^ (1 / r : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    linarith
