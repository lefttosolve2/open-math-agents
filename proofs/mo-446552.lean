import OMAStatements.S_mo_446552

open OMA.S_mo_446552


theorem OMA.solution : type_of% @OMA.S_mo_446552.main := by
  intro n x hn hx
  let f : Set.Icc (0 : ℝ) 1 → ℝ := fun y => (y : ℝ) - n * |x - y|
  have hmem : x ∈ Set.range f := by
    refine ⟨⟨x, hx⟩, ?_⟩
    simp [f]
  have hbound : ∀ a ∈ Set.range f, a ≤ x := by
    rintro a ⟨y, rfl⟩
    change (y : ℝ) - (n : ℝ) * |x - (y : ℝ)| ≤ x
    have hy0 : (0 : ℝ) ≤ (y : ℝ) := y.2.1
    have hy1 : (y : ℝ) ≤ 1 := y.2.2
    have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
    by_cases hyx : (y : ℝ) ≤ x
    · have habs : |x - (y : ℝ)| = x - (y : ℝ) :=
        abs_of_nonneg (sub_nonneg.mpr hyx)
      rw [habs]
      nlinarith
    · have hxy : x ≤ (y : ℝ) := le_of_lt (lt_of_not_ge hyx)
      have habs : |x - (y : ℝ)| = (y : ℝ) - x := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hxy)]
      rw [habs]
      have hmul : ((n : ℝ) - 1) * x ≤ ((n : ℝ) - 1) * (y : ℝ) :=
        mul_le_mul_of_nonneg_left hxy (by linarith)
      nlinarith
  have hbdd : BddAbove (Set.range f) := ⟨x, hbound⟩
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨f ⟨x, hx⟩, by simpa [f] using hmem⟩
    · exact hbound
  · exact le_csSup hbdd hmem
