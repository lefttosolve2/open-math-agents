import Mathlib

/-!
# The global-dimension bound for the group ring of a complex torus

https://mathoverflow.net/questions/436758

The question proposes a global-dimension bound of one over a field for group
rings of complex points of reductive algebraic groups. This is the proposed
bound for the rank-one torus, whose group of complex points is ℂˣ.
-/

open CategoryTheory

namespace OMA.S_mo_436758

theorem main : ∀ (K : Type) [Field K] (M : ModuleCat.{0} (MonoidAlgebra K ℂˣ)),
    HasProjectiveDimensionLE M 1 := by
  sorry

end OMA.S_mo_436758
