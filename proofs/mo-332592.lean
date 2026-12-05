import OMAStatements.S_mo_332592
import Mathlib

open MeasureTheory

 theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by
  intro a ε ha hA hε
  dsimp
  let E : Set ℝ := {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε}
  have hE : E = Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    constructor
    · rintro ⟨⟨hx0, hx1⟩, y, ⟨hy0, hya⟩, hxy⟩
      have hle : x ≤ a + ε := by
        have ht : x - y ≤ ε := (abs_le.mp hxy).2
        linarith
      exact ⟨hx0, le_min hx1 hle⟩
    · intro hx
      have hx0 : 0 ≤ x := hx.1
      have hx1 : x ≤ min 1 (a + ε) := hx.2
      have hxa : x ≤ a + ε := (le_min_iff.mp hx1).2
      by_cases h : x ≤ a
      · refine ⟨⟨hx0, (le_min_iff.mp hx1).1⟩, x, ⟨hx0, h⟩, ?_⟩
        simpa using hε
      · have hax : a ≤ x := le_of_not_ge h
        refine ⟨⟨hx0, (le_min_iff.mp hx1).1⟩, a, ⟨ha, le_rfl⟩, ?_⟩
        rw [abs_of_nonneg]
        · linarith
        · linarith
  constructor
  · exact hE
  · change volume E = _
    rw [hE, Real.volume_Icc, sub_zero]
