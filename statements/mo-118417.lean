import Mathlib

/-
# Isomorphic simple groups

Source: https://mathoverflow.net/questions/118417
-- Credit: @max-otc

Is there a subgroup of index 8 in `SL₄(𝔽₂)`? Such a subgroup would establish
`SL₄(𝔽₂) ≅ A₈`.
-/

namespace OMA.S_mo_118417

theorem main :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 4) (ZMod 2)),
      H.index = 8 := by
  sorry

end OMA.S_mo_118417
