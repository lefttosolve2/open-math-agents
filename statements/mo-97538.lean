import Mathlib

namespace OMA.S_mo_97538

/-- Nakayama's Lemma (Matsumura form): if `N` is a finitely generated `R`-submodule satisfying
`N ≤ I • N`, then there exists `r : R` with `r - 1 ∈ I` such that `r • x = 0` for all `x ∈ N`. -/
theorem main :
    ∀ {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
      (I : Ideal R) (N : Submodule R M),
      N.FG → N ≤ I • N → ∃ r : R, r - 1 ∈ I ∧ ∀ x ∈ N, r • x = 0 := by
  sorry

end OMA.S_mo_97538
