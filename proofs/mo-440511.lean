import OMAStatements.S_mo_440511

namespace OMA.P_mo_440511

open OMA.S_mo_440511

theorem solution : ∀ (K : NNReal) (f : ℝ → ℝ), LipschitzWith K f ↔
    ∀ x h : ℝ, |f (x+h)-f x| ≤ K * |h| := by
  intro K f
  rw [lipschitzWith_iff_dist_le_mul]
  constructor
  · intro hlip x h
    have h1 := hlip (x + h) x
    simpa [Real.dist_eq] using h1
  · intro h x y
    have h1 := h y (x - y)
    rw [Real.dist_eq, Real.dist_eq]
    simpa [add_sub_cancel] using h1

end OMA.P_mo_440511

theorem OMA.solution : type_of% @OMA.S_mo_440511.main := OMA.P_mo_440511.solution
