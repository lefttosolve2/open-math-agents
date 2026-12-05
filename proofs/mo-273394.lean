import OMAStatements.S_mo_273394
open OMA.S_mo_273394
open MeasureTheory ProbabilityTheory
namespace OMAAux_S_mo_273394
open MeasureTheory ProbabilityTheory
theorem main_aux :
    ∀ (φ : ℝ → ℝ), (∀ x > 0, φ (-x) < φ x) →
      ∀ β > 0, Integrable (fun x : ℝ => x * φ (β * x)) (gaussianReal 0 1) →
        0 < ∫ x, x * φ (β * x) ∂gaussianReal 0 1  := by
  intro φ h β hβ hint
  set μ := gaussianReal 0 1 with hμ
  set f : ℝ → ℝ := fun x => x * φ (β * x) with hf
  have sym : μ.map (fun x => -x) = μ := by
    rw [hμ, gaussianReal_map_neg, neg_zero]
  have mp : MeasurePreserving (fun x : ℝ => -x) μ μ := ⟨measurable_neg, sym⟩
  have emb : MeasurableEmbedding (fun x : ℝ => -x) := (MeasurableEquiv.neg ℝ).measurableEmbedding
  have intn : Integrable (fun x => f (-x)) μ := (mp.integrable_comp_emb emb).mpr hint
  have eqn : ∫ x, f (-x) ∂μ = ∫ x, f x ∂μ := mp.integral_comp emb f
  have two : ∫ x, (f x + f (-x)) ∂μ = 2 * ∫ x, f x ∂μ := by
    rw [integral_add hint intn, eqn, two_mul]
  have pos : ∀ x : ℝ, x ≠ 0 → 0 < f x + f (-x) := by
    intro x hx
    have e : f x + f (-x) = x * (φ (β * x) - φ (-(β * x))) := by
      simp only [hf, mul_neg]
      ring
    rw [e]
    rcases lt_or_gt_of_ne hx with neg | p
    · have := h (β * (-x)) (mul_pos hβ (neg_pos.mpr neg))
      rw [mul_neg, neg_neg] at this
      exact mul_pos_of_neg_of_neg neg (sub_neg.mpr this)
    · exact mul_pos p (sub_pos.mpr (h _ (mul_pos hβ p)))
  have : 0 < ∫ x, (f x + f (-x)) ∂μ := by
    have nn : 0 ≤ fun x => f x + f (-x) := by
      intro x
      rcases eq_or_ne x 0 with rfl | hx
      · simp [hf]
      · exact (pos x hx).le
    rw [integral_pos_iff_support_of_nonneg nn (hint.add intn)]
    have : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
    have sub : ({0}ᶜ : Set ℝ) ⊆ Function.support fun x => f x + f (-x) := fun x hx => (pos x hx).ne'
    refine lt_of_lt_of_le ?_ (measure_mono sub)
    rw [prob_compl_eq_one_sub (measurableSet_singleton 0), measure_singleton, tsub_zero]
    exact one_pos
  rw [two] at this
  exact (mul_pos_iff_of_pos_left two_pos).mp this
end OMAAux_S_mo_273394

theorem OMA.solution : type_of% @OMA.S_mo_273394.main := by exact @OMAAux_S_mo_273394.main_aux
