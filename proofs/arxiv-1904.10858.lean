import OMAStatements.S_arxiv_1904_10858

namespace OMA.P_arxiv_1904_10858

open OMA.S_arxiv_1904_10858 MeasureTheory
open scoped ENNReal

theorem solution : type_of% @OMA.S_arxiv_1904_10858.main := by
  intro E _ _ _ μ p q hpq f a b hf hmax ha hb r₁ r₂ c₁ c₂ hc₁ hc₂ x
  have hinner : ∀ t : E,
      (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) ≤ maximal μ p f (x - t) * c₁ := by
    intro t
    have hft : Measurable (fun s => f (x - t - s)) :=
      hf.comp (measurable_const.sub measurable_id)
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r₁) hpq
      hft.aemeasurable ha.aemeasurable
    have h2 : (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r₁) ^ (1 / p) ≤ maximal μ p f (x - t) :=
      le_iSup (fun r : Set.Ioi (0 : ℝ) =>
        (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r₁
    exact h1.trans (mul_le_mul' h2 hc₁)
  have hstep1 :
      (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t ∂ballAverage μ r₂) ≤
      c₁ * ∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂ := by
    calc
      (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t ∂ballAverage μ r₂)
          ≤ ∫⁻ t, (maximal μ p f (x - t) * c₁) * b t ∂ballAverage μ r₂ :=
        lintegral_mono fun t => mul_le_mul_left (hinner t) (b t)
      _ = ∫⁻ t, c₁ * (maximal μ p f (x - t) * b t) ∂ballAverage μ r₂ := by
        congr 1; ext t; ring
      _ = c₁ * ∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂ :=
        lintegral_const_mul _ ((hmax.comp (measurable_const.sub measurable_id)).mul hb)
  have houter :
      (∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂) ≤
        maximal μ p (maximal μ p f) x * c₂ := by
    have hmt : Measurable (fun t => maximal μ p f (x - t)) :=
      hmax.comp (measurable_const.sub measurable_id)
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r₂) hpq
      hmt.aemeasurable hb.aemeasurable
    have h2 : (∫⁻ t, maximal μ p f (x - t) ^ p ∂ballAverage μ r₂) ^ (1 / p) ≤
        maximal μ p (maximal μ p f) x :=
      le_iSup (fun r : Set.Ioi (0 : ℝ) =>
        (∫⁻ t, maximal μ p f (x - t) ^ p ∂ballAverage μ r) ^ (1 / p)) r₂
    exact h1.trans (mul_le_mul' h2 hc₂)
  calc
    (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t ∂ballAverage μ r₂)
        ≤ c₁ * (maximal μ p (maximal μ p f) x * c₂) :=
      hstep1.trans (mul_le_mul_right houter c₁)
    _ = c₁ * c₂ * maximal μ p (maximal μ p f) x := by ring

end OMA.P_arxiv_1904_10858

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858.main :=
  OMA.P_arxiv_1904_10858.solution
