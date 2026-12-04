import OMAStatements.S_mo_83941
import Mathlib

open MeasureTheory ProbabilityTheory
open Set

theorem OMA.solution : type_of% @OMA.S_mo_83941.main := by
  intro α _ P _ π _ f g A hf hg hfb hgb hA
  rcases hfb with ⟨Cf, hCf, hfb⟩
  rcases hgb with ⟨Cg, hCg, hgb⟩
  let μ : Measure (α × α) := π.compProd P
  haveI : IsProbabilityMeasure μ := by
    dsimp [μ]
    infer_instance
  let F : α × α → ℝ := fun z => (f z.2 - f z.1) * g z.1
  let G : α × α → ℝ := fun z => (f z.2 - f z.1) * g z.2
  let H : α × α → ℝ := fun z => (f z.2 - f z.1) * (g z.2 - g z.1)
  let Q : α × α → ℝ := fun z => (f z.1 - f z.2) * g z.1
  have hDf : ∀ z : α × α, |f z.2 - f z.1| ≤ 2 * Cf := by
    intro z
    have h₁ := abs_le.mp (hfb z.1)
    have h₂ := abs_le.mp (hfb z.2)
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hDg : ∀ z : α × α, |g z.2 - g z.1| ≤ 2 * Cg := by
    intro z
    have h₁ := abs_le.mp (hgb z.1)
    have h₂ := abs_le.mp (hgb z.2)
    rw [abs_le]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hFm : Measurable F := by
    dsimp [F]
    exact ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul
      (hg.comp measurable_fst)
  have hGm : Measurable G := by
    dsimp [G]
    exact ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul
      (hg.comp measurable_snd)
  have hHm : Measurable H := by
    dsimp [H]
    exact ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).mul
      ((hg.comp measurable_snd).sub (hg.comp measurable_fst))
  have hQm : Measurable Q := by
    dsimp [Q]
    exact ((hf.comp measurable_fst).sub (hf.comp measurable_snd)).mul
      (hg.comp measurable_fst)
  have hQf : ∀ z : α × α, |f z.1 - f z.2| ≤ 2 * Cf := by
    intro z
    simpa [abs_sub_comm] using hDf z
  have hFb : ∀ z, |F z| ≤ (2 * Cf) * Cg := by
    intro z
    dsimp [F]
    rw [abs_mul]
    exact mul_le_mul (hDf z) (hgb z.1) (abs_nonneg _) (by positivity)
  have hGb : ∀ z, |G z| ≤ (2 * Cf) * Cg := by
    intro z
    dsimp [G]
    rw [abs_mul]
    exact mul_le_mul (hDf z) (hgb z.2) (abs_nonneg _) (by positivity)
  have hHb : ∀ z, |H z| ≤ (2 * Cf) * (2 * Cg) := by
    intro z
    dsimp [H]
    rw [abs_mul]
    exact mul_le_mul (hDf z) (hDg z) (abs_nonneg _) (by positivity)
  have hQb : ∀ z, |Q z| ≤ (2 * Cf) * Cg := by
    intro z
    dsimp [Q]
    rw [abs_mul]
    exact mul_le_mul (hQf z) (hgb z.1) (abs_nonneg _) (by positivity)
  have hbounded :
      ∀ (u : α × α → ℝ) (C : ℝ), 0 ≤ C → Measurable u →
        (∀ z, |u z| ≤ C) → Integrable u μ := by
    intro u C hC hu hb
    refine Integrable.mono' (integrable_const C) hu.aestronglyMeasurable ?_
    filter_upwards with z
    simpa [Real.norm_eq_abs, abs_of_nonneg hC] using hb z
  have hFi : Integrable F μ :=
    hbounded F ((2 * Cf) * Cg) (by positivity) hFm hFb
  have hGi : Integrable G μ :=
    hbounded G ((2 * Cf) * Cg) (by positivity) hGm hGb
  have hHi : Integrable H μ :=
    hbounded H ((2 * Cf) * (2 * Cg)) (by positivity) hHm hHb
  have hQi : Integrable Q μ :=
    hbounded Q ((2 * Cf) * Cg) (by positivity) hQm hQb
  have hAA : MeasurableSet (A ×ˢ A) := hA.prod hA
  have hAC : MeasurableSet (A ×ˢ Aᶜ) := hA.prod hA.compl
  have hAU : MeasurableSet (A ×ˢ (Set.univ : Set α)) :=
    hA.prod MeasurableSet.univ
  have hswap :
      (∫ z in A ×ˢ A, G z ∂(μ.map Prod.swap)) =
        ∫ z in A ×ˢ A, Q z ∂μ := by
    calc
      (∫ z in A ×ˢ A, G z ∂(μ.map Prod.swap))
          = ∫ z, (A ×ˢ A).indicator G z ∂(μ.map Prod.swap) :=
            (integral_indicator hAA).symm
      _ = ∫ z, (A ×ˢ A).indicator G (Prod.swap z) ∂μ :=
            integral_map measurable_swap.aemeasurable
              (hGm.indicator hAA).aestronglyMeasurable
      _ = ∫ z, (A ×ˢ A).indicator Q z ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            rcases z with ⟨x, y⟩
            by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
              simp [Set.indicator, G, Q, hx, hy]
      _ = ∫ z in A ×ˢ A, Q z ∂μ :=
            integral_indicator hAA
  have hcomp :
      (∫ z in A ×ˢ (Set.univ : Set α), F z ∂μ) =
        ∫ x in A, ∫ y, F (x, y) ∂(P x) ∂π := by
    calc
      (∫ z in A ×ˢ (Set.univ : Set α), F z ∂μ)
          = ∫ z, (A ×ˢ (Set.univ : Set α)).indicator F z ∂μ :=
            (integral_indicator hAU).symm
      _ = ∫ x, ∫ y, (A ×ˢ (Set.univ : Set α)).indicator F (x, y)
            ∂(P x) ∂π :=
            integral_compProd (hFi.indicator hAU)
      _ = ∫ x, A.indicator (fun a => ∫ y, F (a, y) ∂(P a)) x ∂π := by
            apply integral_congr_ae
            filter_upwards with x
            by_cases hx : x ∈ A <;> simp [Set.indicator, hx]
      _ = ∫ x in A, ∫ y, F (x, y) ∂(P x) ∂π :=
            integral_indicator hA
  have hL :
      (∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π) =
        ∫ z in A ×ˢ (Set.univ : Set α), F z ∂μ := by
    calc
      (∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π)
          = ∫ x in A, (∫ y, F (x, y) ∂(P x)) ∂π := by
            apply integral_congr_ae
            filter_upwards with x
            dsimp [OMA.S_mo_83941.Delta, F]
            rw [integral_mul_const]
      _ = ∫ z in A ×ˢ (Set.univ : Set α), F z ∂μ := hcomp.symm
  have hsplit :
      (∫ z in A ×ˢ (Set.univ : Set α), F z ∂μ) =
        (∫ z in A ×ˢ A, F z ∂μ) + ∫ z in A ×ˢ Aᶜ, F z ∂μ := by
    calc
      (∫ z in A ×ˢ (Set.univ : Set α), F z ∂μ)
          = ∫ z, (A ×ˢ (Set.univ : Set α)).indicator F z ∂μ :=
            (integral_indicator hAU).symm
      _ = ∫ z, ((A ×ˢ A).indicator F z + (A ×ˢ Aᶜ).indicator F z) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            rcases z with ⟨x, y⟩
            by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
              simp [Set.indicator, hx, hy]
      _ = (∫ z, (A ×ˢ A).indicator F z ∂μ) +
            ∫ z, (A ×ˢ Aᶜ).indicator F z ∂μ :=
            integral_add (hFi.indicator hAA) (hFi.indicator hAC)
      _ = (∫ z in A ×ˢ A, F z ∂μ) + ∫ z in A ×ˢ Aᶜ, F z ∂μ := by
            rw [integral_indicator hAA, integral_indicator hAC]
  have hAAformula :
      (∫ z in A ×ˢ A, F z ∂μ) =
        (-(1 / 2 : ℝ)) * (∫ z in A ×ˢ A, H z ∂μ) +
          (1 / 2 : ℝ) * ((∫ z in A ×ˢ A, G z ∂μ) -
            ∫ z in A ×ˢ A, Q z ∂μ) := by
    have hpoint : ∀ z : α × α,
        F z = (-(1 / 2 : ℝ)) * H z + (1 / 2 : ℝ) * (G z - Q z) := by
      intro z
      dsimp [F, G, H, Q]
      ring
    calc
      (∫ z in A ×ˢ A, F z ∂μ)
          = ∫ z in A ×ˢ A,
              ((-(1 / 2 : ℝ)) * H z + (1 / 2 : ℝ) * (G z - Q z)) ∂μ := by
            apply integral_congr_ae
            filter_upwards with z
            exact hpoint z
      _ = (∫ z in A ×ˢ A, (-(1 / 2 : ℝ)) * H z ∂μ) +
            ∫ z in A ×ˢ A, (1 / 2 : ℝ) * (G z - Q z) ∂μ :=
            integral_add (hHi.integrableOn.const_mul _)
              ((hGi.integrableOn.sub hQi.integrableOn).const_mul _)
      _ = (-(1 / 2 : ℝ)) * (∫ z in A ×ˢ A, H z ∂μ) +
            (1 / 2 : ℝ) * (∫ z in A ×ˢ A, G z ∂μ -
              ∫ z in A ×ˢ A, Q z ∂μ) := by
            rw [integral_const_mul, integral_const_mul]
            rw [integral_sub hGi.integrableOn hQi.integrableOn]
  have hmain :
      (∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π) =
        (-(1 / 2 : ℝ)) * (∫ z in A ×ˢ A, H z ∂μ) +
          (1 / 2 : ℝ) * ((∫ z in A ×ˢ A, G z ∂μ) -
            ∫ z in A ×ˢ A, G z ∂(μ.map Prod.swap)) +
          ∫ z in A ×ˢ Aᶜ, F z ∂μ := by
    calc
      (∫ x in A, OMA.S_mo_83941.Delta P f x * g x ∂π)
          = ∫ z in A ×ˢ (Set.univ : Set α), F z ∂μ := hL
      _ = (∫ z in A ×ˢ A, F z ∂μ) + ∫ z in A ×ˢ Aᶜ, F z ∂μ := hsplit
      _ = ((-(1 / 2 : ℝ)) * (∫ z in A ×ˢ A, H z ∂μ) +
            (1 / 2 : ℝ) * ((∫ z in A ×ˢ A, G z ∂μ) -
              ∫ z in A ×ˢ A, Q z ∂μ)) + ∫ z in A ×ˢ Aᶜ, F z ∂μ := by
            rw [hAAformula]
      _ = (-(1 / 2 : ℝ)) * (∫ z in A ×ˢ A, H z ∂μ) +
            (1 / 2 : ℝ) * ((∫ z in A ×ˢ A, G z ∂μ) -
              ∫ z in A ×ˢ A, G z ∂(μ.map Prod.swap)) +
            ∫ z in A ×ˢ Aᶜ, F z ∂μ := by
            rw [← hswap]
  simpa only [F, G, H, μ] using hmain
