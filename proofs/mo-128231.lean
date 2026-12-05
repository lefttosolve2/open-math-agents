import OMAStatements.S_mo_128231
open OMA.S_mo_128231
namespace OMAAux_S_mo_128231

theorem main_aux : ∀ (X : Type*) [PseudoMetricSpace X] (φ : X → X) (I : X → ℝ) (c : ℝ),
    (∀ x y, dist (φ x) (φ y) ≤ dist x y) →
    (∀ x, I (φ x) = I x + c) →
    (∀ x y, |I x - I y| ≤ dist x y) →
    ∀ x y, |I x - I y| = dist x y → dist (φ x) (φ y) = dist x y  := by
  intro X _ φ I c h1 h2 h3 x y h
  refine le_antisymm (h1 x y) ?_
  have := h3 (φ x) (φ y)
  rw [h2, h2] at this
  rw [← h]
  simpa using this
end OMAAux_S_mo_128231

theorem OMA.solution : type_of% @OMA.S_mo_128231.main := by exact @OMAAux_S_mo_128231.main_aux
