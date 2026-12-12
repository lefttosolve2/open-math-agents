import Mathlib

/-!
# A non-unital nuclear C*-algebra with no tracial states on it or its multipliers

Source: https://mathoverflow.net/questions/413518
Credit: @treybeathard-jpg

The question gives the compact operators on an infinite-dimensional separable Hilbert space
as a starting algebra. The new concrete example is the direct sum of two copies, acting by
block-diagonal operators on the direct sum of the two Hilbert spaces. The formalization
uses the nuclearity and trace hypotheses supplied for the starting algebra. For nonzero
compact operators `S` and `T`, choose `u` and `v` with `T u ≠ 0` and `S v ≠ 0`.
A rank-one operator `R` sending `T u` to `v` gives `SRT ≠ 0`. The proof uses
this primeness to distinguish the example, and derives non-unitality from the
compact-operator representation.

Nuclearity is stated in its completely positive approximation formulation
(Choi–Effros and Kirchberg).
-/

namespace OMA.S_mo_413518

open scoped CStarAlgebra MultiplierAlgebra ComplexOrder

/-- Absence of nonzero bounded positive tracial functionals, equivalently absence of tracial
states by normalizing a nonzero positive functional. -/
def Traceless (A : Type) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ τ : A →L[ℂ] ℂ, (∀ a : A, 0 ≤ τ (star a * a)) →
    (∀ a b : A, τ (a * b) = τ (b * a)) → τ = 0

/-- A finite-dimensional C*-algebra used for completely positive approximations. -/
structure FiniteCStar where
  Carrier : Type
  [alg : CStarAlgebra Carrier]
  [order : PartialOrder Carrier]
  [starOrder : StarOrderedRing Carrier]
  [finite : FiniteDimensional ℂ Carrier]

instance (F : FiniteCStar) : CStarAlgebra F.Carrier := F.alg
instance (F : FiniteCStar) : PartialOrder F.Carrier := F.order
instance (F : FiniteCStar) : StarOrderedRing F.Carrier := F.starOrder
instance (F : FiniteCStar) : FiniteDimensional ℂ F.Carrier := F.finite

/-- Point-norm approximation by completely positive contractions through finite-dimensional
C*-algebras. -/
def Nuclear (A : Type) [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] : Prop :=
  ∀ (s : Finset A) (ε : ℝ), 0 < ε →
    ∃ (F : FiniteCStar) (φ : A →CP F.Carrier) (ψ : F.Carrier →CP A),
      (∀ a : A, ‖φ a‖ ≤ ‖a‖) ∧ (∀ b : F.Carrier, ‖ψ b‖ ≤ ‖b‖) ∧
      ∀ a ∈ s, ‖ψ (φ a) - a‖ < ε

/-- Non-unitality as the absence of a two-sided multiplicative identity. -/
def NoIdentity (A : Type) [Mul A] : Prop :=
  ¬∃ e : A, ∀ a : A, e * a = a ∧ a * e = a

/-- Primeness in the form that no nonzero pair satisfies `a * A * b = 0`. -/
def PrimeMul (A : Type) [Mul A] [Zero A] : Prop :=
  ∀ a b : A, a ≠ 0 → b ≠ 0 → ∃ r : A, a * r * b ≠ 0

/-- Taking the direct sum of two copies of the supplied compact-operator algebra gives
another non-unital nuclear traceless example with traceless multiplier algebra. -/
theorem main :
    ∀ {H A : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (j : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (hj : Function.Injective j)
    (hK : ∀ T : H →L[ℂ] H, (∃ a : A, j a = T) ↔ IsCompactOperator T)
    (hH : ¬ FiniteDimensional ℂ H) (hn : Nuclear A)
    (ht : Traceless A) (hm : Traceless (𝓜(ℂ, A))),
    NoIdentity (A × A) ∧ Nuclear (A × A) ∧ Traceless (A × A) ∧
      Traceless (𝓜(ℂ, A × A)) ∧ ¬ Nonempty ((A × A) ≃+* A) := by
  sorry

end OMA.S_mo_413518
