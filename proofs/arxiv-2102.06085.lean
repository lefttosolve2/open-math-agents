import OMAStatements.S_arxiv_2102_06085
import Mathlib

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2102_06085.main := by
  intro T θ e B hθ0 hθ1 hH hBc hBsub hB hderiv t ht
  obtain ⟨C, hC⟩ := hH
  have h0mem : (0 : ℝ) ∈ Icc 0 T := ⟨le_refl 0, ht.1.trans ht.2⟩
  -- the image of B is Lebesgue null, since Hoelder maps scale Hausdorff measures
  have h1 : volume (e '' B) = 0 := by
    have := (hC.mono hBsub).hausdorffMeasure_image_le hθ0 (d := 1) zero_le_one
    rw [mul_one, hB, mul_zero] at this
    rw [← hausdorffMeasure_real]
    exact nonpos_iff_eq_zero.mp this
  -- the image of the set where the derivative vanishes is Lebesgue null (Sard)
  have h2 : volume (e '' (Icc 0 T \ B)) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) ?_ ?_
    · intro x hx
      exact hasFDerivWithinAt_iff_hasDerivWithinAt.mpr ((hderiv x hx).mono diff_subset)
    · intro x hx
      simp
  have h3 : volume (e '' Icc 0 T) = 0 := by
    have hsub : e '' Icc 0 T ⊆ e '' B ∪ e '' (Icc 0 T \ B) := by
      rw [← image_union]
      apply image_mono
      intro x hx
      by_cases hxB : x ∈ B
      · exact Or.inl hxB
      · exact Or.inr ⟨hx, hxB⟩
    exact measure_mono_null hsub (measure_union_null h1 h2)
  have hconn : IsPreconnected (e '' Icc 0 T) :=
    isPreconnected_Icc.image e (hC.continuousOn hθ0)
  by_contra hne
  have key : ∀ a b : ℝ, a ∈ e '' Icc 0 T → b ∈ e '' Icc 0 T → a < b → False := by
    intro a b ha hb hab
    have hs := hconn.Icc_subset ha hb
    have hz := measure_mono_null hs h3
    rw [Real.volume_Icc, ENNReal.ofReal_eq_zero] at hz
    linarith
  rcases lt_or_gt_of_ne hne with h | h
  · exact key _ _ ⟨t, ht, rfl⟩ ⟨0, h0mem, rfl⟩ h
  · exact key _ _ ⟨0, h0mem, rfl⟩ ⟨t, ht, rfl⟩ h
