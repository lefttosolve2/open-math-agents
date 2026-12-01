import OMAStatements.S_mo_80910
open Set Complex OMA.S_mo_80910

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_80910.main) := by
  intro h
  have hd : Domain slitPlane := ⟨isOpen_slitPlane, ((starConvex_slitPlane (z := 1) (by norm_num [Complex.lt_def])).isPathConnected one_mem_slitPlane).isConnected, ⟨1, one_mem_slitPlane⟩⟩
  let x : ℂ := ⟨-5, -1⟩
  let y : ℂ := ⟨-5, 1⟩
  have hx : x ∈ slitPlane \ (∅ : Set ℂ) := ⟨Or.inr (by norm_num [x]), by simp⟩
  have hy : y ∈ slitPlane \ (∅ : Set ℂ) := ⟨Or.inr (by norm_num [y]), by simp⟩
  obtain ⟨p, hp, p0, p1, hm, hv⟩ := h slitPlane ∅ hd (empty_subset _) (by simp [NullProjections]) x y hx hy 1 (by norm_num)
  have hc : ContinuousOn (fun s => (p s).im) (Icc 0 1) := continuous_im.comp_continuousOn hp
  have hh : 0 ∈ Icc (p 0).im (p 1).im := by norm_num [p0, p1, x, y, Set.mem_Icc]
  obtain ⟨t, ht, ht0⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc hh
  have hpos : 0 < (p t).re := (hm t ht).1.resolve_right (by simpa using ht0)
  have he := (eVariationOn.edist_le p (by norm_num : (0:ℝ) ∈ Icc 0 1) ht).trans hv
  rw [edist_dist, p0, ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  have hab := abs_re_le_norm (x - p t)
  have hdist : dist x y = 2 := by norm_num [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply, x, y]
  rw [hdist, Complex.dist_eq] at he
  rw [Complex.sub_re] at hab
  change abs (-5 - (p t).re) ≤ _ at hab
  linarith [neg_le_abs (-5 - (p t).re)]
