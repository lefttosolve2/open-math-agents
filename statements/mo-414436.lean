import Mathlib

/-!
# Compatibility of the Kazhdan–Lusztig action and the Bernstein relation

https://mathoverflow.net/questions/414436

The simple-reflection operator in Chriss and Ginzburg, Theorem 7.2.16, satisfies
the Bernstein relation when a character acts by multiplication by its inverse.
The identity is evaluated on all elements of the weight-lattice group algebra
over the Laurent coefficient ring, with the displayed quotients computed in
its fraction field.
-/

namespace OMA.S_mo_414436

abbrev Coeff := LaurentPolynomial ℤ

abbrev Characters (Λ : Type*) [AddCommGroup Λ] := AddMonoidAlgebra Coeff Λ

noncomputable def character {Λ : Type*} [AddCommGroup Λ] (weight : Λ) : Characters Λ :=
  AddMonoidAlgebra.single weight 1

noncomputable section

variable {Λ : Type*} [AddCommGroup Λ] [UniqueSums Λ]

abbrev includeChar : Characters Λ →+* FractionRing (Characters Λ) :=
  algebraMap _ _

def q : FractionRing (Characters Λ) :=
  includeChar (algebraMap Coeff (Characters Λ) (LaurentPolynomial.T 1))

def rootOperator (s : Λ ≃+ Λ) (α : Λ) (f : Characters Λ) :
    FractionRing (Characters Λ) :=
  let a := includeChar (character α)
  let sf := includeChar (AddMonoidAlgebra.mapDomainRingEquiv Coeff s f)
  (includeChar f - sf) / (a - 1) -
    q * (includeChar f - sf * a) / (a - 1)

theorem main :
    ∀ (Λ : Type) [AddCommGroup Λ] [UniqueSums Λ]
      (s : Λ ≃+ Λ) (α weight : Λ) (hα : α ≠ 0) (f : Characters Λ),
      rootOperator s α (character (-weight) * f) =
        includeChar (character (-s weight)) * rootOperator s α f +
          (q - 1) * (includeChar (character (-weight)) - includeChar (character (-s weight))) /
            (1 - includeChar (character α)) * includeChar f := by
  sorry

end

end OMA.S_mo_414436
