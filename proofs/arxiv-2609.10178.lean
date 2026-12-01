import OMAStatements.S_arxiv_2609_10178
import Mathlib

open MeasureTheory

namespace OMA.PContract

/-- Weighted Cauchy-Schwarz via the variance trick. -/
theorem wcs {X : Type*} [MeasurableSpace X] (ν : Measure X) (k g : X → ℝ)
    (hk0 : ∀ v, 0 ≤ k v) (hk : Integrable k ν) (hkg : Integrable (fun v => k v * g v) ν)
    (hkg2 : Integrable (fun v => k v * g v ^ 2) ν) (hm : 0 < ∫ v, k v ∂ν) :
    (∫ v, k v * g v ∂ν) ^ 2 ≤ (∫ v, k v ∂ν) * ∫ v, k v * g v ^ 2 ∂ν := by
  obtain ⟨m, hm_def⟩ : ∃ m, m = ∫ v, k v ∂ν := ⟨_, rfl⟩
  obtain ⟨a, ha_def⟩ : ∃ a, a = ∫ v, k v * g v ∂ν := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, b = ∫ v, k v * g v ^ 2 ∂ν := ⟨_, rfl⟩
  have e : (fun v => k v * (m * g v - a) ^ 2) =
      fun v => m ^ 2 * (k v * g v ^ 2) - (2 * m * a) * (k v * g v) + a ^ 2 * k v := by
    funext v; ring
  have hI : ∫ v, k v * (m * g v - a) ^ 2 ∂ν = m ^ 2 * b - 2 * m * a * a + a ^ 2 * m := by
    rw [e, integral_add, integral_sub, integral_const_mul, integral_const_mul,
      integral_const_mul, ← hm_def, ← ha_def, ← hb_def]
    all_goals first
      | exact (hkg2.const_mul _).sub (hkg.const_mul _)
      | exact hk.const_mul _
      | exact hkg2.const_mul _
      | exact hkg.const_mul _
  have h0 : 0 ≤ ∫ v, k v * (m * g v - a) ^ 2 ∂ν :=
    integral_nonneg fun v => mul_nonneg (hk0 v) (sq_nonneg _)
  rw [hI] at h0
  rw [← hm_def, ← ha_def, ← hb_def]
  rw [← hm_def] at hm
  have h1 : 0 ≤ m * (m * b - a ^ 2) := by nlinarith
  have h2 : 0 ≤ m * b - a ^ 2 := by
    by_contra h
    have h' := not_le.mp h
    nlinarith
  nlinarith

end OMA.PContract

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_10178.main := by
  intro X _ μ _ R c B hc0 hc1 hR hRb hrow hcol f hf hfi hf2 hf0
  have hRl : ∀ u, Measurable (R u) := fun u => hR.comp measurable_prodMk_left
  have hRr : ∀ v, Measurable (fun u => R u v) := fun v => hR.comp measurable_prodMk_right
  have hRn : ∀ u v, ‖R u v‖ ≤ B := fun u v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hRb u v).1])]
    exact (hRb u v).2
  have hKn : ∀ u v, ‖R u v - c‖ ≤ B := fun u v => by
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(hRb u v).1])]
    linarith [(hRb u v).2]
  have hK0 : ∀ u v, 0 ≤ R u v - c := fun u v => by linarith [(hRb u v).1]
  have hRi : ∀ u, Integrable (R u) μ := fun u =>
    Integrable.of_bound (hRl u).aestronglyMeasurable B (ae_of_all _ (hRn u))
  have hRi' : ∀ v, Integrable (fun u => R u v) μ := fun v =>
    Integrable.of_bound (hRr v).aestronglyMeasurable B (ae_of_all _ (fun u => hRn u v))
  have hKi : ∀ u, Integrable (fun v => R u v - c) μ := fun u => (hRi u).sub (integrable_const c)
  have hrowK : ∀ u, ∫ v, (R u v - c) ∂μ = 1 - c := by
    intro u
    rw [integral_sub (hRi u) (integrable_const c), hrow u, integral_const]
    simp
  have hcolK : ∀ v, ∫ u, (R u v - c) ∂μ = 1 - c := by
    intro v
    rw [integral_sub (hRi' v) (integrable_const c), hcol v, integral_const]
    simp
  have hRf : ∀ u, Integrable (fun v => R u v * f v) μ := fun u =>
    hfi.bdd_mul (hRl u).aestronglyMeasurable (ae_of_all _ (hRn u))
  have hKf : ∀ u, Integrable (fun v => (R u v - c) * f v) μ := fun u =>
    hfi.bdd_mul ((hRl u).sub measurable_const).aestronglyMeasurable (ae_of_all _ (hKn u))
  have hKf2 : ∀ u, Integrable (fun v => (R u v - c) * f v ^ 2) μ := fun u =>
    hf2.bdd_mul ((hRl u).sub measurable_const).aestronglyMeasurable (ae_of_all _ (hKn u))
  have step1 : ∀ u, ∫ v, R u v * f v ∂μ = ∫ v, (R u v - c) * f v ∂μ := by
    intro u
    have e : (fun v => (R u v - c) * f v) = fun v => R u v * f v - c * f v := by
      funext v; ring
    rw [e, integral_sub (hRf u) (hfi.const_mul c), integral_const_mul, hf0]
    ring
  have step2 : ∀ u, (∫ v, R u v * f v ∂μ) ^ 2 ≤ (1 - c) * ∫ v, (R u v - c) * f v ^ 2 ∂μ := by
    intro u
    rw [step1 u, ← hrowK u]
    exact OMA.PContract.wcs μ (fun v => R u v - c) f (hK0 u) (hKi u) (hKf u) (hKf2 u)
      (by rw [hrowK u]; linarith)
  have hF : Integrable (Function.uncurry fun u v => (R u v - c) * f v ^ 2) (μ.prod μ) := by
    have h1 : Integrable (fun p : X × X => f p.2 ^ 2) (μ.prod μ) := hf2.comp_snd μ
    exact h1.bdd_mul (f := fun p : X × X => R p.1 p.2 - c) (c := B)
      (hR.sub measurable_const).aestronglyMeasurable (ae_of_all _ (fun p => hKn p.1 p.2))
  have hint : ∫ u, ∫ v, (R u v - c) * f v ^ 2 ∂μ ∂μ = (1 - c) * ∫ v, f v ^ 2 ∂μ := by
    rw [integral_integral_swap hF]
    have e : ∀ v, ∫ u, (R u v - c) * f v ^ 2 ∂μ = (1 - c) * f v ^ 2 := by
      intro v
      rw [integral_mul_const, hcolK v]
    simp_rw [e]
    rw [integral_const_mul]
  calc ∫ u, (∫ v, R u v * f v ∂μ) ^ 2 ∂μ
      ≤ ∫ u, (1 - c) * ∫ v, (R u v - c) * f v ^ 2 ∂μ ∂μ := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ (fun u => by simp only [Pi.zero_apply]; exact sq_nonneg _)
        · exact (hF.integral_prod_left).const_mul (1 - c)
        · exact ae_of_all _ step2
    _ = (1 - c) * ((1 - c) * ∫ v, f v ^ 2 ∂μ) := by rw [integral_const_mul, hint]
    _ = (1 - c) ^ 2 * ∫ v, f v ^ 2 ∂μ := by ring
