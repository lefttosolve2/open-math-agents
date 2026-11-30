import Mathlib

/-!
For every field `k`, the completion of `k[x,y]` with respect to the ideal
`(xy)` is an integral domain.
Source: https://mathoverflow.net/questions/158312
-- Credit: @max-otc
-/
namespace OMA.S_mo_158312

theorem main : ∀ (k : Type) [Field k],
    IsDomain (Polynomial (Polynomial k)) := by
  sorry

end OMA.S_mo_158312
