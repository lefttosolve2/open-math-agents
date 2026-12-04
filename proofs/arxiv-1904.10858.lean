import OMAStatements.S_arxiv_1904_10858
import Mathlib

open MeasureTheory
open scoped ENNReal

open OMA.S_arxiv_1904_10858 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858.main := by
  intro E _ _ _ μ p q hpq f a b hf hM ha hb r₁ r₂ c₁ c₂ hc₁ hc₂ x
  have hinner : ∀ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) ≤ maximal μ p f (x - t) * c₁ := by
    intro t
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r₁) hpq
      (f := fun s => f (x - t - s)) (g := a)
      ((hf.comp (measurable_const.sub measurable_id)).aemeasurable) ha.aemeasurable
    refine le_trans h1 (mul_le_mul' ?_ hc₁)
    exact le_iSup (fun r : Set.Ioi (0 : ℝ) =>
      (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r₁
  calc (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t ∂ballAverage μ r₂)
      ≤ ∫⁻ t, (maximal μ p f (x - t) * c₁) * b t ∂ballAverage μ r₂ :=
        lintegral_mono fun t => mul_le_mul_left (hinner t) _
    _ = c₁ * ∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂ := by
        have hmeas : Measurable (fun t => maximal μ p f (x - t) * b t) :=
          (hM.comp (measurable_const.sub measurable_id)).mul hb
        rw [← lintegral_const_mul c₁ hmeas]
        congr 1; funext t; ring
    _ ≤ c₁ * (c₂ * maximal μ p (maximal μ p f) x) := by
        gcongr
        have h2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r₂) hpq
          (f := fun t => maximal μ p f (x - t)) (g := b)
          ((hM.comp (measurable_const.sub measurable_id)).aemeasurable) hb.aemeasurable
        refine le_trans h2 ?_
        rw [mul_comm]
        refine mul_le_mul' hc₂ ?_
        exact le_iSup (fun r : Set.Ioi (0 : ℝ) =>
          (∫⁻ s, maximal μ p f (x - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r₂
    _ = c₁ * c₂ * maximal μ p (maximal μ p f) x := by ring
