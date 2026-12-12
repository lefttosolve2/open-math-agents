import OMAStatements.S_arxiv_2309_13663

/-!
The functional expression in (4.3) and the asserted value in (4.5) of
Hernández-Hernández and Padilla-Longoria give incompatible bounds at
inner radius 1 and outer radius 2.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2309_13663.main) := by
  intro h
  specialize h 1 2 (by norm_num) (by norm_num)
  let f : ℝ → ℝ := fun z => (1 / 3) * (7 - 6 / z - z ^ 2)
  have hsup : sSup (f '' Set.Ioo 1 2) ≤ 1 := by
    apply csSup_le
    · exact ⟨_, 3 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩
      have hzpos : 0 < z := by linarith
      have hdiv : 3 ≤ 6 / z := (le_div_iff₀ hzpos).2 (by linarith)
      have hsquare : 1 ≤ z ^ 2 := by nlinarith [sq_nonneg (z - 1)]
      dsimp [f]
      linarith
  have heq : sSup (f '' Set.Ioo 1 2) = 7 / 3 - (1 / 3) * (3 : ℝ) ^ ((2 : ℝ) / 3) := by
    norm_num [f] at h ⊢
    exact h
  have hp : (3 : ℝ) ^ ((2 : ℝ) / 3) ≤ 3 := by
    calc
      _ ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := Real.rpow_one _
  linarith
