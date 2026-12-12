import OMAStatements.S_mo_331760

theorem OMA.solution : type_of% @OMA.S_mo_331760.main := by
  refine ⟨fun x => 2 * x, fun x => if x < 1 / 2 then 2 * x - 1 else 2 * x, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    exact ⟨by linarith, by ring⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    have : ¬ x < 1 / 2 := by linarith
    simp only [this, if_false]
    exact ⟨by linarith, by ring, by nlinarith, trivial⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := hx
    simp only [h2, if_true]
    exact ⟨by linarith, by ring, by nlinarith, by linarith⟩
  · exact Set.Ioo_infinite (by norm_num)
  · intro x hx y hy hxy
    simp only at hxy
    have hx0 : 0 < x := by linarith [hx.1]
    have hy0 : 0 < y := by linarith [hy.1]
    nlinarith
