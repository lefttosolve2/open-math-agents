import OMAStatements.S_arxiv_2102_06085
import Mathlib

namespace Ax210206085

open MeasureTheory

theorem main' (T : ℝ) (θ : NNReal) (e : ℝ → ℝ) (B : Set ℝ) (hθ : 0 < θ)
    (hH : ∃ C : NNReal, HolderOnWith C θ e (Set.Icc 0 T)) (hBs : B ⊆ Set.Icc 0 T)
    (hB0 : MeasureTheory.Measure.hausdorffMeasure (θ : ℝ) B = 0)
    (hd : ∀ t ∈ Set.Icc 0 T \ B, HasDerivWithinAt e 0 (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T, e t = e 0 := by
  obtain ⟨C, hC⟩ := hH
  have h1 : volume (e '' B) = 0 := by
    have h := (hC.mono hBs).hausdorffMeasure_image_le hθ (d := 1) zero_le_one
    rw [mul_one, hB0, mul_zero] at h
    rw [← MeasureTheory.hausdorffMeasure_real]
    exact nonpos_iff_eq_zero.mp h
  have h2 : volume (e '' (Set.Icc 0 T \ B)) = 0 := by
    refine MeasureTheory.addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) ?_ ?_
    · intro x hx
      have h3 : HasFDerivWithinAt e (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ))
          (Set.Icc 0 T \ B) x := ((hd x hx).mono Set.sdiff_subset).hasFDerivWithinAt
      have e0 : (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (0 : ℝ)) = 0 := by
        ext
        simp
      rw [e0] at h3
      exact h3
    · intro x _
      simp [ContinuousLinearMap.det]
  have h3 : volume (e '' Set.Icc 0 T) = 0 := by
    have hunion : Set.Icc 0 T = B ∪ (Set.Icc 0 T \ B) := (Set.union_sdiff_cancel hBs).symm
    rw [hunion, Set.image_union]
    exact measure_union_null h1 h2
  have hcont : ContinuousOn e (Set.Icc 0 T) := hC.continuousOn hθ
  have hpre : IsPreconnected (e '' Set.Icc 0 T) := isPreconnected_Icc.image e hcont
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_refl 0, ht.1.trans ht.2⟩
  have ha : e t ∈ e '' Set.Icc 0 T := ⟨t, ht, rfl⟩
  have hb : e 0 ∈ e '' Set.Icc 0 T := ⟨0, h0, rfl⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hsub := hpre.Icc_subset ha hb
    have h4 : volume (Set.Icc (e t) (e 0)) = 0 := measure_mono_null hsub h3
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h4
    linarith
  · have hsub := hpre.Icc_subset hb ha
    have h4 : volume (Set.Icc (e 0) (e t)) = 0 := measure_mono_null hsub h3
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at h4
    linarith

end Ax210206085

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085.main := fun T θ e B hθ _ hH _ hBs hB0 hd => Ax210206085.main' T θ e B hθ hH hBs hB0 hd
