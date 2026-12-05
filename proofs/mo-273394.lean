import OMAStatements.S_mo_273394

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hf
  let μ := gaussianReal 0 1
  let f : ℝ → ℝ := fun x => x * φ (β * x)
  let g : ℝ → ℝ := fun x => f (-x)
  change Integrable f μ at hf
  change 0 < ∫ x, f x ∂μ
  have hneg : Measurable (fun x : ℝ => -x) := measurable_neg
  have hmap : μ.map (fun x => -x) = μ := by
    simp [μ, gaussianReal_map_neg]
  have hf' : Integrable f (μ.map (fun x => -x)) := by simpa only [hmap] using hf
  have hg : Integrable g μ := by
    exact (integrable_map_measure hf'.aestronglyMeasurable hneg.aemeasurable).mp hf'
  have hi : (∫ x, g x ∂μ) = ∫ x, f x ∂μ := by
    change (∫ x, f (-x) ∂μ) = ∫ x, f x ∂μ
    rw [← integral_map hneg.aemeasurable hf'.aestronglyMeasurable, hmap]
  have hp (x : ℝ) (hx : x ≠ 0) : 0 < (f + g) x := by
    have hfactor : (f + g) x = x * (φ (β * x) - φ (-(β * x))) := by
      change x * φ (β * x) + -x * φ (β * -x) = _
      rw [mul_neg]
      ring
    rw [hfactor]
    rcases lt_or_gt_of_ne hx with hx | hx
    · have h := hφ (-(β * x)) (neg_pos.mpr (mul_neg_of_pos_of_neg hβ hx))
      rw [neg_neg] at h
      exact mul_pos_of_neg_of_neg hx (sub_neg.mpr h)
    · exact mul_pos hx (sub_pos.mpr (hφ (β * x) (mul_pos hβ hx)))
  have hnonneg : 0 ≤ f + g := by
    intro x
    by_cases hx : x = 0
    · subst x
      simp [f, g]
    · exact (hp x hx).le
  have hsupport : Function.support (f + g) = ({0} : Set ℝ)ᶜ := by
    ext x
    simp only [Function.mem_support, mem_compl_iff, mem_singleton_iff]
    exact ⟨fun h hx => h (by simp [hx, f, g]), fun h => (hp x h).ne'⟩
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hpos : 0 < ∫ x, (f + g) x ∂μ := by
    rw [integral_pos_iff_support_of_nonneg hnonneg (hf.add hg), hsupport,
      measure_compl (measurableSet_singleton _) (by simp)]
    simp
  change 0 < ∫ x, f x + g x ∂μ at hpos
  rw [integral_add hf hg, hi] at hpos
  linarith
