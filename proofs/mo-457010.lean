import OMAStatements.S_mo_457010
import Mathlib

/-!
# MO 457010: the quadratic Gauss sum polynomial over `𝔽₅`

`∑_{k < 5} x^(k²) = 1 + 2x + 2x⁴` for every `x ∈ ZMod 5`, checked by `decide`.
-/

namespace OMA.P457010

theorem main' : ∀ x : ZMod 5,
    (∑ k ∈ Finset.range 5, x^(k^2)) = 1 + 2*x + 2*x^4 := by
  decide

end OMA.P457010

theorem OMA.solution : type_of% @OMA.S_mo_457010.main := OMA.P457010.main'
