import OMAStatements.S_arxiv_2004_09860
import Mathlib

namespace OMA.PCapillary

open scoped NNReal

theorem key (S : ℝ → ℝ) (L : ℝ≥0) (hmono : Monotone S) (hlip : LipschitzWith L S) (a b : ℝ) :
    (∫ z in (0 : ℝ)..b, z * deriv S z) - (∫ z in (0 : ℝ)..a, z * deriv S z)
      ≤ b * (S b - S a) := by
  have hac : ∀ x y : ℝ, AbsolutelyContinuousOnInterval S x y := fun x y =>
    (hlip.lipschitzOnWith (s := Set.uIcc x y)).absolutelyContinuousOnInterval
  have hint : ∀ x y : ℝ, IntervalIntegrable (fun z => z * deriv S z) MeasureTheory.volume x y :=
    fun x y => (hac x y).intervalIntegrable_deriv.continuousOn_mul continuousOn_id
  rw [intervalIntegral.integral_interval_sub_left (hint 0 b) (hint 0 a),
    ← (hac a b).integral_deriv_eq_sub, ← intervalIntegral.integral_const_mul, ← sub_nonpos,
    ← intervalIntegral.integral_sub (hint a b) ((hac a b).intervalIntegrable_deriv.const_mul b)]
  have e : (fun z => z * deriv S z - b * deriv S z) = fun z => -((b - z) * deriv S z) := by
    funext z
    ring
  rw [e, intervalIntegral.integral_neg, neg_nonpos]
  rcases le_total a b with hab | hab
  · exact intervalIntegral.integral_nonneg hab
      (fun z hz => mul_nonneg (by linarith [hz.2]) hmono.deriv_nonneg)
  · rw [intervalIntegral.integral_symm, neg_nonneg]
    have h2 : (fun z => (b - z) * deriv S z) = fun z => -((z - b) * deriv S z) := by
      funext z
      ring
    rw [h2, intervalIntegral.integral_neg, neg_nonpos]
    exact intervalIntegral.integral_nonneg hab
      (fun z hz => mul_nonneg (by linarith [hz.1]) hmono.deriv_nonneg)

end OMA.PCapillary

theorem OMA.solution : type_of% @OMA.S_arxiv_2004_09860.main := by
  intro S L hmono hlip _ oc nN nW dt hdt
  dsimp only
  constructor
  · field_simp
    ring
  · rw [div_le_iff₀ hdt, mul_div_assoc', div_mul_cancel₀ _ hdt.ne']
    unfold OMA.S_arxiv_2004_09860.capillaryEnergy
    exact OMA.PCapillary.key S L hmono hlip oc (nN - nW)
