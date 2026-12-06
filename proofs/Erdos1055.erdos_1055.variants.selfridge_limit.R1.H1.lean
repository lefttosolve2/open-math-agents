import OMAReductions.R_Erdos1055_erdos_1055_variants_selfridge_limit_R1

/-!
Proof of `H1` for `Erdos1055.erdos_1055.variants.selfridge_limit.R1`.
-/

open scoped Classical in
theorem OMA.solution :
    OMA.R_Erdos1055_erdos_1055_variants_selfridge_limit_R1.H1 := by
  rintro ⟨M, hM, hq⟩
  refine ⟨M, fun r => ?_⟩
  obtain ⟨q, hqp, hqc, hqM⟩ := hq r
  have hp_le : (Erdos1055.p r : ℝ) ≤ (q : ℝ) := by
    have hnat : Erdos1055.p r ≤ q := by
      unfold Erdos1055.p
      exact Nat.find_min' (Erdos1055.exists_p r) ⟨hqp, hqc⟩
    exact Nat.cast_le.mpr hnat
  have hpM : (Erdos1055.p r : ℝ) ≤ M ^ (r : ℕ) := hp_le.trans hqM
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast r.pos
  have hr_inv : (0 : ℝ) ≤ 1 / (r : ℝ) := by positivity
  have hM0 : 0 ≤ M := by linarith
  calc
    (Erdos1055.p r : ℝ) ^ (1 / r : ℝ)
        ≤ (M ^ (r : ℕ)) ^ (1 / (r : ℝ)) := Real.rpow_le_rpow (Nat.cast_nonneg _) hpM hr_inv
    _ = M ^ (((r : ℕ) : ℝ) * (1 / (r : ℝ))) := by
        rw [← Real.rpow_natCast M (r : ℕ), ← Real.rpow_mul hM0]
    _ = M ^ (1 : ℝ) := by rw [mul_one_div_cancel hr_pos.ne']
    _ = M := Real.rpow_one M
