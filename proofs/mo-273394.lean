import OMAStatements.S_mo_273394
import Mathlib

open MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by
  intro φ hφ β hβ hint
  have hmap : (gaussianReal 0 1).map (fun x : ℝ => -x) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have h0 : gaussianReal 0 1 ({0} : Set ℝ) = 0 :=
    (gaussianReal_absolutelyContinuous 0 one_ne_zero) Real.volume_singleton
  have hint' : Integrable (fun x : ℝ => (-x) * φ (β * (-x))) (gaussianReal 0 1) := by
    have h1 : Integrable (fun x : ℝ => x * φ (β * x))
        ((gaussianReal 0 1).map (fun x : ℝ => -x)) := by rw [hmap]; exact hint
    exact h1.comp_measurable measurable_neg
  have hint_eq : ∫ x : ℝ, (-x) * φ (β * (-x)) ∂(gaussianReal 0 1)
      = ∫ x : ℝ, x * φ (β * x) ∂(gaussianReal 0 1) := by
    have h2 := integral_map (μ := gaussianReal 0 1) (φ := fun x : ℝ => -x)
      measurable_neg.aemeasurable (f := fun x : ℝ => x * φ (β * x))
      (by rw [hmap]; exact hint.aestronglyMeasurable)
    rw [hmap] at h2
    exact h2.symm
  have hg : ∀ x : ℝ, x ≠ 0 → 0 < x * φ (β * x) + (-x) * φ (β * (-x)) := by
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · have h3 := hφ (β * -x) (mul_pos hβ (neg_pos.2 h))
      have e : -(β * -x) = β * x := by ring
      rw [e] at h3
      nlinarith [mul_pos (neg_pos.2 h) (sub_pos.2 h3)]
    · have h3 := hφ (β * x) (mul_pos hβ h)
      have e : β * -x = -(β * x) := by ring
      rw [e]
      nlinarith [mul_pos h (sub_pos.2 h3)]
  have hpos : 0 < ∫ x : ℝ, (x * φ (β * x) + (-x) * φ (β * (-x))) ∂(gaussianReal 0 1) := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsub : ({0}ᶜ : Set ℝ) ⊆
          Function.support (fun x : ℝ => x * φ (β * x) + (-x) * φ (β * (-x))) := by
        intro x hx
        exact (hg x hx).ne'
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [prob_compl_eq_one_sub (measurableSet_singleton 0), h0]
      simp
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with x hx
      exact (hg x hx).le
    · exact hint.add hint'
  rw [integral_add hint hint', hint_eq] at hpos
  linarith
