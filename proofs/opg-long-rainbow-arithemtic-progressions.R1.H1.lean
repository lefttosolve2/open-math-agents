import OMAReductions.R_opg_long_rainbow_arithemtic_progressions_R1

/-!
# Proof of `opg-long-rainbow-arithemtic-progressions.R1.H1`

Bridge from integer quadratic bounds on `T k` to real `Θ(k²)` constants.
-/

theorem OMA.solution : OMA.R_opg_long_rainbow_arithemtic_progressions_R1.H1 := by
  rintro ⟨a, b, ha, hk⟩
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbR : (0 : ℝ) < (b : ℝ) + 1 := by positivity
  refine ⟨(a : ℝ)⁻¹, (b : ℝ) + 1, inv_pos.mpr haR, hbR, fun k hk3 => ?_⟩
  rcases hk k hk3 with ⟨hlo, hhi⟩
  have hloR : (k : ℝ) ^ 2 ≤ (a : ℝ) * (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) := by
    exact_mod_cast hlo
  have hhiR : (OMA.S_opg_long_rainbow_arithemtic_progressions.T k : ℝ) ≤ (b : ℝ) * (k : ℝ) ^ 2 := by
    exact_mod_cast hhi
  constructor
  · have hmul := mul_le_mul_of_nonneg_left hloR (inv_nonneg.mpr haR.le)
    rwa [inv_mul_cancel_left₀ haR.ne'] at hmul
  · have hk2_nn : 0 ≤ (k : ℝ) ^ 2 := sq_nonneg (k : ℝ)
    nlinarith
