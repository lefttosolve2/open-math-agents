import OMAStatements.S_arxiv_1904_10858
import Mathlib

open MeasureTheory OMA.S_arxiv_1904_10858

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858.main := by
  intro E _ _ _ μ p q hpq f a b hf hMf ha hb r₁ r₂ c₁ c₂ h₁ h₂ x
  -- Step 1: Hoelder on the inner integral.
  have step1 : ∀ t : E, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁)
      ≤ c₁ * maximal μ p f (x - t) := by
    intro t
    have hm : AEMeasurable (fun s => f (x - t - s)) (ballAverage μ r₁) :=
      (hf.comp (measurable_const.sub measurable_id)).aemeasurable
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r₁) hpq hm ha.aemeasurable
    have hle : (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r₁) ^ (1 / p)
        ≤ maximal μ p f (x - t) :=
      le_iSup (fun r : Set.Ioi (0 : ℝ) =>
        (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r₁
    calc (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁)
        ≤ (∫⁻ s, f (x - t - s) ^ p ∂ballAverage μ r₁) ^ (1 / p)
            * (∫⁻ s, a s ^ q ∂ballAverage μ r₁) ^ (1 / q) := h
      _ ≤ maximal μ p f (x - t) * c₁ := mul_le_mul' hle h₁
      _ = c₁ * maximal μ p f (x - t) := mul_comm _ _
  -- Step 2: Hoelder on the outer integral.
  have hm2 : Measurable (fun t => maximal μ p f (x - t)) :=
    hMf.comp (measurable_const.sub measurable_id)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r₂) hpq hm2.aemeasurable
    hb.aemeasurable
  have hle : (∫⁻ t, maximal μ p f (x - t) ^ p ∂ballAverage μ r₂) ^ (1 / p)
      ≤ maximal μ p (maximal μ p f) x :=
    le_iSup (fun r : Set.Ioi (0 : ℝ) =>
      (∫⁻ s, maximal μ p f (x - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r₂
  have h' : (∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂)
      ≤ maximal μ p (maximal μ p f) x * c₂ := h.trans (mul_le_mul' hle h₂)
  calc (∫⁻ t, (∫⁻ s, f (x - t - s) * a s ∂ballAverage μ r₁) * b t ∂ballAverage μ r₂)
      ≤ ∫⁻ t, c₁ * (maximal μ p f (x - t) * b t) ∂ballAverage μ r₂ :=
        lintegral_mono fun t => by
          rw [← mul_assoc]
          exact mul_le_mul' (step1 t) le_rfl
    _ = c₁ * ∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂ :=
        lintegral_const_mul _ (hm2.mul hb)
    _ ≤ c₁ * (maximal μ p (maximal μ p f) x * c₂) := mul_le_mul' le_rfl h'
    _ = c₁ * c₂ * maximal μ p (maximal μ p f) x := by ring
