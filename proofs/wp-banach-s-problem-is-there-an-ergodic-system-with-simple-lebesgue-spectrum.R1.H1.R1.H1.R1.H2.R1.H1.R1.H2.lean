import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1
-- Adapted from OpenAI openai/math @3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0.
open MeasureTheory
open scoped Topology
theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  dsimp only [OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2]
  intro f hc hp e he
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hf := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f) (μ:=μ)
  have hs := (Real.continuous_sqrt.comp hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ:=μ)
  have ha := ((hc.sub (continuous_const (y:=(1:ℝ)))).abs).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _) (μ:=μ)
  have h1 := integral_mono (hf.sub (integrable_const (1:ℝ))) ha (fun x=>le_abs_self (f x-1))
  have h2 := integral_mono ((integrable_const (1:ℝ)).sub ha) hs (fun x=>by
    change 1-|f x-1|≤Real.sqrt (f x)
    by_cases h : f x ≤ 1
    · rw [abs_of_nonpos (by linarith : f x-1≤0)]
      nlinarith [Real.sq_sqrt (hp x), Real.sqrt_nonneg (f x), mul_nonneg (hp x) (sub_nonneg.mpr h)]
    · have h' := Real.sqrt_le_sqrt (le_of_not_ge h)
      rw [Real.sqrt_one] at h'; linarith [abs_nonneg (f x-1)])
  change Integrable (fun x=>|f x-1|) μ at ha
  simp only [Pi.sub_apply] at h1 h2
  rw [integral_sub hf (integrable_const _)] at h1
  rw [integral_sub (integrable_const _) ha] at h2
  change (∫x,|f x-1| ∂μ)<e at he
  simp only [integral_const,probReal_univ,one_smul] at h1 h2
  change (∫ z,f z ∂μ)<1+e ∧ 1-e<(∫z,Real.sqrt (f z) ∂μ)
  change (∫z,f z ∂μ)-1 ≤ ∫z,|f z-1| ∂μ at h1
  change 1-(∫z,|f z-1| ∂μ) ≤ ∫z,Real.sqrt (f z) ∂μ at h2
  constructor <;> linarith
