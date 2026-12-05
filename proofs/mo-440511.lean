import OMAStatements.S_mo_440511
open OMA.S_mo_440511
namespace OMAAux_S_mo_440511

theorem main_aux : ∀ (K : NNReal) (f : ℝ → ℝ), LipschitzWith K f ↔
    ∀ x h : ℝ, |f (x+h)-f x| ≤ K * |h|  := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro h x t
    have := h (x + t) x
    simpa [Real.dist_eq] using this
  · intro h x y
    have := h y (x - y)
    simpa [Real.dist_eq] using this
end OMAAux_S_mo_440511

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := by exact @OMAAux_S_mo_440511.main_aux
