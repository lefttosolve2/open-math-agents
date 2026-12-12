import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3
import Mathlib

-- Write L z = (z - 1) ^ m * g z near 1 with g analytic and g 1 nonzero. At z = 1 + 2 ^ (-n) the
-- power contributes -m * n * log 2 to the logarithm, and log of the norm of g stays bounded.

open Filter Topology in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3.H2 := by
  intro L m hL hm
  obtain ⟨g, hg, hg0, hev⟩ := (meromorphicOrderAt_eq_int_iff hL).mp hm
  have hz := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R3.dyadic_approach
  have hev' := hz.eventually hev
  have hgc : Tendsto (fun n : ℕ => g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))) atTop (𝓝 (g 1)) :=
    hg.continuousAt.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  have hlog : Tendsto (fun n : ℕ => Real.log ‖g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖) atTop
      (𝓝 (Real.log ‖g 1‖)) :=
    (Real.continuousAt_log (norm_ne_zero_iff.mpr hg0)).tendsto.comp
      (continuous_norm.continuousAt.tendsto.comp hgc)
  have hdiv : Tendsto (fun n : ℕ => Real.log ‖g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖ / (n:ℝ)) atTop
      (𝓝 0) := hlog.div_atTop tendsto_natCast_atTop_atTop
  have hmain : Tendsto (fun n : ℕ => -(m:ℝ) * Real.log 2 +
      Real.log ‖g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ))‖ / (n:ℝ)) atTop (𝓝 (-(m:ℝ) * Real.log 2)) := by
    simpa using (tendsto_const_nhds (x := -(m:ℝ) * Real.log 2)).add hdiv
  refine hmain.congr' ?_
  filter_upwards [hev', eventually_ge_atTop 1, hgc.eventually_ne hg0] with n hn hn1 hgn
  have hn' : L (1 + (((1/2 : ℝ)^n : ℝ) : ℂ)) =
      (1 + (((1/2 : ℝ)^n : ℝ) : ℂ) - 1) ^ m • g (1 + (((1/2 : ℝ)^n : ℝ) : ℂ)) := hn
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn1
  have hsub : (1 + (((1/2 : ℝ)^n : ℝ) : ℂ) - 1) = (((1/2 : ℝ)^n : ℝ) : ℂ) := by ring
  have hhalf : Real.log (1/2 : ℝ) = - Real.log 2 := by rw [one_div, Real.log_inv]
  have hp : (0:ℝ) < (1/2 : ℝ)^n := by positivity
  rw [hn', hsub, norm_smul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hp.le,
    Real.log_mul (zpow_ne_zero _ hp.ne') (norm_ne_zero_iff.mpr hgn), Real.log_zpow, Real.log_pow,
    hhalf]
  field_simp
