import OMAStatements.S_mo_380342

namespace OMA.P_mo_380342

open MeasureTheory

theorem solution : type_of% @OMA.S_mo_380342.main := by
  intro L r hr h2r
  have hset : {x : ℝ | x ∈ Set.Ioo 0 L ∧ min |x| |x - L| < r} =
      Set.Ioo 0 r ∪ Set.Ioo (L - r) L := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_Ioo, lt_min_iff, min_lt_iff]
    constructor
    · rintro ⟨⟨hx0, hxL⟩, h1 | h2⟩
      · rw [abs_of_pos hx0] at h1
        exact Or.inl ⟨hx0, h1⟩
      · rw [abs_of_neg (by linarith)] at h2
        exact Or.inr ⟨by linarith, hxL⟩
    · rintro (⟨hx0, hxr⟩ | ⟨hxLr, hxL⟩)
      · refine ⟨⟨hx0, by linarith⟩, Or.inl ?_⟩
        rwa [abs_of_pos hx0]
      · refine ⟨⟨by linarith, hxL⟩, Or.inr ?_⟩
        rw [abs_of_neg (by linarith)]
        linarith
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) r) (Set.Ioo (L - r) L) := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2, h2.1]
  rw [hset, measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
    show L - (L - r) = r by ring, ← ENNReal.ofReal_add hr hr, ← two_mul]

end OMA.P_mo_380342

theorem OMA.solution : type_of% @OMA.S_mo_380342.main :=
  OMA.P_mo_380342.solution
