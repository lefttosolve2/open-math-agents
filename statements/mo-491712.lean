import Mathlib

/-!
# Anisotropy of the canonical group algebra involution

The coefficient argument in the answer to MathOverflow 491712 shows that
anisotropy of finite sums of conjugate squares over the field implies
anisotropy of the canonical involution on the algebra of any finite group.
https://mathoverflow.net/questions/491712
-/

open scoped BigOperators MonoidAlgebra

namespace OMA.S_mo_491712

noncomputable def groupStar {K G : Type*} [Field K] [StarRing K] [Group G] [Fintype G]
    (a : K[G]) : K[G] :=
  MonoidAlgebra.ofCoeff (Finsupp.equivFunOnFinite.symm fun g : G => star (a.coeff g⁻¹))

theorem main :
    ∀ (K G : Type) [Field K] [StarRing K] [Group G] [Fintype G],
      (∀ (ι : Type) [Fintype ι] (x : ι → K),
        (∑ i, star (x i) * x i) = 0 → ∀ i, x i = 0) →
      ∀ a : K[G], groupStar a * a = 0 → a = 0 := by
  sorry

end OMA.S_mo_491712
