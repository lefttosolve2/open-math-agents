import Mathlib

namespace OMA.S_mo_50033

/-- Burnside's Lemma (Cauchy–Frobenius Lemma): for a finite group `G` acting on a finite set `X`,
the sum of the numbers of fixed points of elements of `G` equals the number of orbits times `|G|`. -/
theorem main :
    ∀ (G X : Type) [Group G] [MulAction G X] [Fintype G]
      [(g : G) → Fintype ↑(MulAction.fixedBy X g)]
      [Fintype (Quotient (MulAction.orbitRel G X))],
      ∑ g : G, Fintype.card ↑(MulAction.fixedBy X g) =
        Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by
  sorry

end OMA.S_mo_50033
