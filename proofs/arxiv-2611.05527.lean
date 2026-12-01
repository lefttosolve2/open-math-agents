import OMAStatements.S_arxiv_2611_05527

open OMA.S_arxiv_2611_05527

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_05527.main := by
  intro d F G L c hF hG hc x y
  dsimp
  have hline : ConvexOn ℝ Set.univ (G ∘ AffineMap.lineMap (k := ℝ) x y) := by
    simpa using hc.comp_affineMap (AffineMap.lineMap (k := ℝ) x y)
  have hparam : HasDerivAt (fun t : ℝ => t • (y - x) + x) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).add_const x
  have hline' : HasDerivAt (G ∘ AffineMap.lineMap (k := ℝ) x y) (fderiv ℝ G x (y - x)) 0 := by
    simpa only [Function.comp_def, AffineMap.lineMap_apply_module'] using
      (hG x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hparam (by simp)
  have hs := hline.deriv_le_slope (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
    zero_lt_one hline'.differentiableAt
  rw [hline'.deriv] at hs
  simp [slope_def_field, Function.comp_def] at hs
  have hderiv :
      fderiv ℝ (fun z => F z + G z + (L z + c)) x = fderiv ℝ F x + fderiv ℝ G x + L :=
    (((hF x).hasFDerivAt.add (hG x).hasFDerivAt).add (L.hasFDerivAt.add_const c)).fderiv
  have hEq : divergence (fun z => F z + G z + (L z + c)) y x =
      divergence F y x + divergence G y x := by
    unfold divergence
    rw [hderiv]
    simp only [add_apply, map_sub]
    ring
  refine ⟨hEq, ?_⟩
  rw [hEq]
  unfold divergence
  rw [map_sub (fderiv ℝ G x)]
  linarith
