import Mathlib

/-!
# The convolution inverse on symmetric powers

Barbara Fantechi and Lothar Göttsche, *Chern-Schwartz-MacPherson classes of symmetric powers
and applications*, Lemma 3.10.
https://arxiv.org/abs/2610.31826

An effective zero-cycle is a finitely supported function of point multiplicities. In each
decomposition of a fixed cycle, the second summand is specified by one bounded multiplicity
per support point. The constant function convoluted with the signed reduced-cycle indicator
is the indicator of the zero cycle.
-/

namespace OMA.S_arxiv_2610_31826

open scoped BigOperators Classical

def signedMultiplicity (m : ℕ) : ℤ :=
  if m = 0 then 1 else if m = 1 then -1 else 0

theorem main : ∀ {α : Type*} (ξ : α →₀ ℕ),
    (∑ η : (i : ξ.support) → Fin (ξ i.val + 1),
      ∏ i : ξ.support, signedMultiplicity (η i).val) = if ξ = 0 then 1 else 0 := by
  sorry

end OMA.S_arxiv_2610_31826
