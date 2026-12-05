import OMAReductions.R_Green32_green_32_variants_log_regime_R1

open Filter Asymptotics

theorem OMA.solution : OMA.R_Green32_green_32_variants_log_regime_R1.H2 := by
  intro ω hω
  have hlog : Tendsto (fun p : ℕ => Real.log p) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 := hω.isLittleO.def (show (0 : ℝ) < 1 / 2 by norm_num)
  have h2 := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (show (0 : ℝ) < 1 / 40 by norm_num)
  filter_upwards [h1, h2, hlog.eventually_gt_atTop 100, eventually_gt_atTop 0] with p a b c d
  have hp : (0 : ℝ) < p := by exact_mod_cast d
  simp only [Pi.sub_apply, Real.norm_eq_abs, Function.comp_apply, id_eq] at a b
  rw [abs_of_pos (show 0 < 10 * Real.log p by linarith), abs_le] at a
  rw [abs_of_pos (show 0 < Real.log p by linarith), abs_of_pos hp] at b
  constructor
  · linarith [a.1]
  · linarith [a.2]
