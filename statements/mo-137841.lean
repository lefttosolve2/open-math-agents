import Mathlib

/-!
# Could a non-algebraically closed PAC field be a finite extension of an ordered field?

Source: https://mathoverflow.net/questions/137841
Credit: @nlhoahiep

Question, as the source states it: "Could a non-algebraically closed PAC field be a finite
extension of an ordered field?" / "Is there such an example? Or it is known that a pseudo
algebraically closed field which is a finite extension of a formally real field is algebraically
closed?"

Conventions (standard readings, none stated otherwise in the source):
* An ordered field is a field `K` equipped with `[LinearOrder K]` and `IsStrictOrderedRing K`.
  By the Artin–Schreier theorem, a field admits such an ordering if and only if it is formally
  real, matching both the title ("ordered field") and the body ("formally real field").
* A finite extension `L / K` is encoded as `[Field L] [Algebra K L]` together with
  `Module.Finite K L` (equivalently `FiniteDimensional K L`).
* A field `L` is pseudo algebraically closed (`IsPAC L`) if every nonempty geometrically integral
  variety defined over `L` has an `L`-rational point. Passing to a nonempty affine open subvariety,
  this is equivalent to requiring that every finitely generated commutative `L`-algebra `A`
  (`Algebra.FiniteType L A`) whose base change `A ⊗[L] AlgebraicClosure L` is an integral domain
  (`IsDomain`, which includes `Nontrivial` and thus excludes the empty variety) admits an
  `L`-algebra homomorphism `A →ₐ[L] L`. Since every finitely generated `L`-algebra is a quotient of
  `MvPolynomial (Fin n) L` in the same universe as `L`, quantifying over `A : Type u` loses
  nothing.
* Algebraically closed is Mathlib's `IsAlgClosed L`.
* Both `K` and `L` are quantified in `Type` (`Type 0`). Since being an ordered field, having a
  finite field extension of a fixed degree, being PAC (first-order axiomatizable in the language
  of rings), and failing to be algebraically closed (witnessed by a single nonconstant polynomial
  without a root) are first-order properties, downward Löwenheim–Skolem ensures that such a pair
  exists in some universe if and only if a countable pair exists in `Type`.

`main` states the positive answer to the title and first question (the existence of such a
non-algebraically closed PAC finite extension of an ordered field); its negation is the second
question.
-/

namespace OMA.S_mo_137841

open scoped TensorProduct

universe u

/-- A field `L` is pseudo algebraically closed (PAC) if every nonempty geometrically integral
affine variety over `L` has an `L`-rational point: equivalently, every finitely generated
commutative `L`-algebra `A` whose base change `A ⊗[L] AlgebraicClosure L` is an integral domain
admits an `L`-algebra homomorphism `A →ₐ[L] L`. -/
def IsPAC (L : Type u) [Field L] : Prop :=
  ∀ (A : Type u) [CommRing A] [Algebra L A] [Algebra.FiniteType L A],
    IsDomain (A ⊗[L] AlgebraicClosure L) → Nonempty (A →ₐ[L] L)

theorem main :
    ∃ (K L : Type) (_ : Field K) (_ : LinearOrder K) (_ : Field L) (_ : Algebra K L),
      IsStrictOrderedRing K ∧ Module.Finite K L ∧ IsPAC L ∧ ¬ IsAlgClosed L := by
  sorry

end OMA.S_mo_137841
