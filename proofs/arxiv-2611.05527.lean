import OMAStatements.S_arxiv_2611_05527

open Set OMA.S_arxiv_2611_05527

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hcv x y
  dsimp
  have hL : HasFDerivAt (fun z => L z + c) L x := L.hasFDerivAt.add_const c
  have hD := ((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add hL
  have he : divergence (fun z => F z + G z + (L z + c)) y x =
      divergence F y x + divergence G y x := by
    unfold divergence
    have hDf : fderiv ℝ (fun z => F z + G z + (L z + c)) x =
        fderiv ℝ F x + fderiv ℝ G x + L := hD.fderiv
    rw [hDf]
    simp only [ContinuousLinearMap.add_apply, map_sub L]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  apply le_add_of_nonneg_right
  let J := ContinuousLinearMap.toSpanSingleton ℝ (y - x)
  let p : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) := J.toLinearMap.toAffineMap +ᵥ
    (AffineMap.const ℝ ℝ x)
  have hp (t : ℝ) : p t = J t + x := rfl
  have hp₀ : p 0 = x := by simp [hp]
  have hp₁ : p 1 = y := by simp [hp, J]
  have hcp : ConvexOn ℝ univ (G ∘ p) := by
    simpa using hcv.comp_affineMap p
  have hP : HasFDerivAt p J 0 := J.hasFDerivAt.add_const x
  have hDG := ((show HasFDerivAt G (fderiv ℝ G x) (p 0) by
    rw [hp₀]; exact (hG x).hasFDerivAt).comp 0 hP).hasDerivAt
  have hlo := hcp.le_slope_of_hasDerivAt (mem_univ (0 : ℝ)) (mem_univ 1) zero_lt_one hDG
  simp [Function.comp_def, slope, hp₀, hp₁, J] at hlo
  unfold divergence
  rw [map_sub]
  linarith
