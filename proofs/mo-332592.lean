import OMAStatements.S_mo_332592
open OMA.S_mo_332592
open MeasureTheory
namespace OMAAux_S_mo_332592
open MeasureTheory
theorem main_aux : ∀ a ε : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ ε →
    let E := {x : ℝ | x ∈ Set.Icc 0 1 ∧ ∃ y ∈ Set.Icc 0 a, |x - y| ≤ ε}
    E = Set.Icc 0 (min 1 (a + ε)) ∧ volume E = ENNReal.ofReal (min 1 (a + ε))  := by
  intro a ε ha ha1 hε E
  have hE : E = Set.Icc 0 (min 1 (a + ε)) := by
    ext x
    constructor
    · rintro ⟨⟨h0, h1⟩, y, ⟨_, hy⟩, hxy⟩
      have := (abs_le.1 hxy).2
      exact ⟨h0, le_min h1 (by linarith)⟩
    · rintro ⟨h0, h1⟩
      refine ⟨⟨h0, h1.trans (min_le_left _ _)⟩, min x a, ⟨le_min h0 ha, min_le_right _ _⟩, ?_⟩
      have h2 : x ≤ a + ε := h1.trans (min_le_right _ _)
      rw [abs_le]
      rcases min_choice x a with h | h
      · rw [h]
        constructor <;> linarith
      · have := min_le_left x a
        rw [h] at this ⊢
        constructor <;> linarith
  refine ⟨hE, ?_⟩
  rw [hE, Real.volume_Icc, sub_zero]
end OMAAux_S_mo_332592

theorem OMA.solution : type_of% @OMA.S_mo_332592.main := by exact @OMAAux_S_mo_332592.main_aux
