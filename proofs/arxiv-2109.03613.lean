import OMAStatements.S_arxiv_2109_03613

open OMA.S_arxiv_2109_03613

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_03613.main := by
  intro A _ a b u z hda hdb hA hB
  have ha := hda.hasFDerivAt
  have hb := hdb.hasFDerivAt
  have hg := (((((ha.add_const 1).pow 2).const_mul A).add
    (((hb.add_const 1).pow 2).const_mul (1 / 2 : ℝ))).sub_const (3 / 2 : ℝ)).sub (ha.const_mul 3)
  have hfun : densityCorrection A a b = fun z => A * (a z + 1) ^ 2 + (1 / 2 : ℝ) * (b z + 1) ^ 2 - 3 / 2 - 3 * a z := by
    funext w; simp [densityCorrection, effectivePressure]
  have hmd : materialDeriv u (densityCorrection A a b) z =
      2 * A * (a z + 1) * materialDeriv u a z + (b z + 1) * materialDeriv u b z - 3 * materialDeriv u a z := by
    simp only [materialDeriv]
    have hg' : HasFDerivAt (fun z => A * (a z + 1) ^ 2 + (1 / 2 : ℝ) * (b z + 1) ^ 2 - 3 / 2 - 3 * a z) _ z := hg
    rw [hfun, hg'.fderiv]
    simp
    ring
  rw [hmd]
  have e1 : materialDeriv u a z = -(1 + a z) * spatialDiv u z := by linear_combination hA
  have e2 : materialDeriv u b z = -(1 + b z) * spatialDiv u z := by linear_combination hB
  rw [e1, e2]
  simp only [densityCorrection, effectivePressure]
  ring
