import OMAStatements.S_mo_392907

namespace OMA.P_mo_392907

open OMA.S_mo_392907

theorem solution : ∀ (f : ℝ → ℝ) (K : ℝ),
    (∀ x y, |f x - f y| ≤ K * |x - y|) →
    ∀ x h : ℝ, h ≠ 0 →
      |f (x - h) + f (x + h) - 2 * f x| / |h| ≤ 2 * K := by
  intro f K hK x h hh
  have h1 : |f (x - h) - f x| ≤ K * |h| := by
    simpa [sub_sub_cancel_left, abs_neg] using hK (x - h) x
  have h2 : |f (x + h) - f x| ≤ K * |h| := by
    simpa [add_sub_cancel_left] using hK (x + h) x
  have htri : |f (x - h) + f (x + h) - 2 * f x| ≤ |f (x - h) - f x| + |f (x + h) - f x| := by
    have : f (x - h) + f (x + h) - 2 * f x = (f (x - h) - f x) + (f (x + h) - f x) := by ring
    rw [this]
    exact abs_add_le _ _
  have habs_pos : 0 < |h| := abs_pos.mpr hh
  rw [div_le_iff₀ habs_pos]
  linarith

end OMA.P_mo_392907

theorem OMA.solution : type_of% @OMA.S_mo_392907.main := OMA.P_mo_392907.solution
