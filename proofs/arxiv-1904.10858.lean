import OMAStatements.S_arxiv_1904_10858

open OMA.S_arxiv_1904_10858 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_10858.main := by
  intro E _ _ _ μ p q hpq f a b hf hfm ha hb r₁ r₂ c₁ c₂ h₁ h₂ x
  have hstep (g k : E → ℝ≥0∞) (hg : Measurable g) (hk : Measurable k)
      (r : Set.Ioi (0 : ℝ)) (c : ℝ≥0∞)
      (hc : (∫⁻ s, k s ^ q ∂ballAverage μ r) ^ (1 / q) ≤ c) (y : E) :
      (∫⁻ s, g (y - s) * k s ∂ballAverage μ r) ≤ maximal μ p g y * c := by
    have hg' : Measurable (fun s => g (y - s)) := hg.comp (measurable_const.sub measurable_id)
    refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (ballAverage μ r) hpq
      hg'.aemeasurable hk.aemeasurable).trans ?_
    have hmax : (∫⁻ s, g (y - s) ^ p ∂ballAverage μ r) ^ (1 / p) ≤ maximal μ p g y :=
      le_iSup (fun r : Set.Ioi (0 : ℝ) =>
        (∫⁻ s, g (y - s) ^ p ∂ballAverage μ r) ^ (1 / p)) r
    exact (mul_le_mul_left hmax _).trans (mul_le_mul_right hc _)
  calc
    _ ≤ ∫⁻ t, c₁ * (maximal μ p f (x - t) * b t) ∂ballAverage μ r₂ := by
      apply lintegral_mono
      intro t
      dsimp only
      rw [← mul_assoc, mul_comm c₁]
      exact mul_le_mul_left (hstep f a hf ha r₁ c₁ h₁ (x - t)) _
    _ = c₁ * (∫⁻ t, maximal μ p f (x - t) * b t ∂ballAverage μ r₂) := by
      rw [lintegral_const_mul]
      exact (hfm.comp (measurable_const.sub measurable_id)).mul hb
    _ ≤ c₁ * (maximal μ p (maximal μ p f) x * c₂) :=
      mul_le_mul_right (hstep _ _ hfm hb r₂ c₂ h₂ x) _
    _ = _ := by ac_rfl
