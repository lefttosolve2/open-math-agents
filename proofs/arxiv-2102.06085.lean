import OMAStatements.S_arxiv_2102_06085
import Mathlib

namespace P14arxiv210206085
open MeasureTheory

theorem null_interval {S : Set ℝ} (hS : IsPreconnected S) (h0 : volume S = 0) {a b : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) : a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hsub : Set.Icc a b ⊆ S := hS.Icc_subset ha hb
    have := measure_mono (μ := volume) hsub
    rw [h0, Real.volume_Icc] at this
    have hpos : (0 : ENNReal) < ENNReal.ofReal (b - a) := ENNReal.ofReal_pos.mpr (by linarith)
    exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)
  · have hsub : Set.Icc b a ⊆ S := hS.Icc_subset hb ha
    have := measure_mono (μ := volume) hsub
    rw [h0, Real.volume_Icc] at this
    have hpos : (0 : ENNReal) < ENNReal.ofReal (a - b) := ENNReal.ofReal_pos.mpr (by linarith)
    exact absurd (lt_of_lt_of_le hpos this) (lt_irrefl _)

end P14arxiv210206085

open P14arxiv210206085 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085.main := by
  intro T θ e B hθ0 _ hC _ hBsub hBnull hder t ht
  obtain ⟨C, hC⟩ := hC
  have hcont : ContinuousOn e (Set.Icc 0 T) := hC.continuousOn hθ0
  have h1 : volume (e '' B) = 0 := by
    rw [← hausdorffMeasure_real]
    refine le_antisymm ?_ (by positivity)
    calc μH[1] (e '' B) ≤ (C : ENNReal) ^ (1 : ℝ) * μH[(θ : ℝ) * 1] B :=
          (hC.mono hBsub).hausdorffMeasure_image_le hθ0 zero_le_one
      _ = 0 := by rw [mul_one, hBnull, mul_zero]
  have h2 : volume (e '' (Set.Icc 0 T \ B)) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ))
    · intro x hx
      exact ((hder x hx).mono Set.diff_subset).hasFDerivWithinAt
    · intro x _
      simp
  have h3 : volume (e '' Set.Icc 0 T) = 0 := by
    have : Set.Icc 0 T = B ∪ (Set.Icc 0 T \ B) := (Set.union_diff_cancel hBsub).symm
    rw [this, Set.image_union]
    exact measure_union_null h1 h2
  have hT : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl _, ht.1.trans ht.2⟩
  exact null_interval (isPreconnected_Icc.image e hcont) h3 ⟨t, ht, rfl⟩ ⟨0, hT, rfl⟩
