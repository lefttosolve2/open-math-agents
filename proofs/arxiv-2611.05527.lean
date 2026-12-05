import OMAStatements.S_arxiv_2611_05527
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hconv x y H
  have hH : HasFDerivAt H (fderiv ℝ F x + fderiv ℝ G x + L) x :=
    ((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add (L.hasFDerivAt.add_const c)
  have e1 : OMA.S_arxiv_2611_05527.divergence H y x
      = OMA.S_arxiv_2611_05527.divergence F y x + OMA.S_arxiv_2611_05527.divergence G y x := by
    unfold OMA.S_arxiv_2611_05527.divergence
    rw [hH.fderiv]
    simp only [H, ContinuousLinearMap.add_apply, map_sub]
    ring
  have e2 : 0 ≤ OMA.S_arxiv_2611_05527.divergence G y x := by
    unfold OMA.S_arxiv_2611_05527.divergence
    have hg : ConvexOn ℝ Set.univ
        (G ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))) := by
      simpa using hconv.comp_affineMap (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d))
    have hd : HasDerivAt (G ∘ (AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)))
        (fderiv ℝ G x (y - x)) 0 := by
      have h1 : HasFDerivAt G (fderiv ℝ G x)
          ((AffineMap.lineMap x y : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d)) (0 : ℝ)) := by
        rw [AffineMap.lineMap_apply_zero]
        exact (hG x).hasFDerivAt
      exact h1.comp_hasDerivAt (0 : ℝ) AffineMap.hasDerivAt_lineMap
    have h3 := hg.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ 1) zero_lt_one hd
    rw [slope_def_field] at h3
    simp only [Function.comp_apply, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one,
      sub_zero, div_one] at h3
    linarith
  exact ⟨e1, by rw [e1]; linarith⟩
