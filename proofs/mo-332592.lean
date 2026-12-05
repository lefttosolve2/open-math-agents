import OMAStatements.S_mo_332592

namespace OMA.P_mo_332592

open OMA.S_mo_332592 MeasureTheory

theorem solution : ∀ a ε : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ ε →
    let E := {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε}
    E = Set.Icc 0 (min 1 (a + ε)) ∧ volume E = ENNReal.ofReal (min 1 (a + ε)) := by
  intro a ε ha ha1 hε
  dsimp only
  have hE : {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε} =
      Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_Icc, le_min_iff]
    constructor
    · rintro ⟨⟨hx0, hx1⟩, ⟨y, ⟨hy0, hya⟩, hxy⟩⟩
      refine ⟨hx0, hx1, ?_⟩
      linarith [(abs_le.mp hxy).2]
    · rintro ⟨hx0, hx1, hxaε⟩
      refine ⟨⟨hx0, hx1⟩, min x a, ⟨le_min hx0 ha, min_le_right x a⟩, ?_⟩
      rw [abs_le]
      by_cases hxa : x ≤ a
      · rw [min_eq_left hxa]
        constructor <;> linarith
      · rw [min_eq_right (le_of_not_ge hxa)]
        constructor <;> linarith
  refine ⟨hE, ?_⟩
  rw [hE, Real.volume_Icc, sub_zero]

end OMA.P_mo_332592

theorem OMA.solution : type_of% @OMA.S_mo_332592.main := OMA.P_mo_332592.solution
