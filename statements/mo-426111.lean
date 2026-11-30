import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp
import Mathlib.LinearAlgebra.Finsupp.Defs
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Chow ring of the affine line with doubled origin

MathOverflow question 426111.
https://mathoverflow.net/questions/426111

In the divisor presentation, the closed points are the two origins and the monic
irreducible polynomials other than X. The exponent at X in a polynomial
contributes at both origins because the two coordinates agree on the punctured line.
Principal divisors of nonzero rational functions are differences of polynomial divisors,
so the latter generate the submodule of rational equivalences. In codimension zero,
the unique component gives the unit, and the product
of two codimension-one classes vanishes by dimension.
-/

namespace OMA.S_mo_426111

abbrev OtherPoint (k : Type*) [Field k] :=
  {p : Polynomial k // Irreducible p ∧ p.Monic ∧ p ≠ Polynomial.X}

abbrev ZeroCycle (k : Type*) [Field k] := ℤ × ℤ × (OtherPoint k →₀ ℤ)

def principalDivisor (k : Type*) [Field k] :
    (ℤ × (OtherPoint k →₀ ℤ)) →ₗ[ℤ] ZeroCycle k where
  toFun w := (w.1, w.1, w.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def polynomialDivisor {k : Type*} [Field k] (p : Polynomial k) : ZeroCycle k := by
  classical
  let f := factorization p
  exact principalDivisor k
    (f Polynomial.X, (f.subtypeDomain _).mapRange Int.ofNat rfl)

noncomputable def principalRelations (k : Type*) [Field k] : Submodule ℤ (ZeroCycle k) :=
  Submodule.span ℤ (Set.range fun p : {p : Polynomial k // p ≠ 0} => polynomialDivisor p.1)

abbrev DivisorClass (k : Type*) [Field k] :=
  ZeroCycle k ⧸ principalRelations k

abbrev ChowRing (k : Type*) [Field k] := TrivSqZeroExt ℤ (DivisorClass k)

theorem main : ∀ (k : Type) [Field k],
    ∃ e : ChowRing k ≃ₐ[ℤ] TrivSqZeroExt ℤ ℤ,
      ∀ (a b : ℤ) (D : OtherPoint k →₀ ℤ),
        e (TrivSqZeroExt.inr (Submodule.Quotient.mk ((a, b, D) : ZeroCycle k))) =
          TrivSqZeroExt.inr (a - b) := by
  sorry

end OMA.S_mo_426111
