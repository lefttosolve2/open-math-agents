import Mathlib

namespace OMA.S_mo_13322

/-!
MathOverflow 13322: A vector space has the same dimension as its dual iff it is finite dimensional
https://mathoverflow.net/questions/13322

For any field `K` and any `K`-vector space `V` in the same universe,
`Module.rank K (Module.Dual K V) = Module.rank K V`
if and only if `V` is finite-dimensional (`Module.Finite K V`).
-/

universe u

theorem main :
    ∀ (K V : Type u) [Field K] [AddCommGroup V] [Module K V],
      Module.rank K (Module.Dual K V) = Module.rank K V ↔ Module.Finite K V := by
  sorry

end OMA.S_mo_13322
