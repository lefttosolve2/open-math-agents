import Mathlib

/-!
# Existence of an affine variety with homotopy type of suspension of another affine variety

Source: https://mathoverflow.net/questions/401200

Let `X` be a complex affine variety. Does there exist another complex affine variety `Y` having the
homotopy type of the (unreduced) topological suspension of `X`?

Formalization notes:
- A complex affine variety is represented as the complex zero locus `MvPolynomial.zeroLocus ℂ I` of
  a prime ideal `I` in `MvPolynomial (Fin n) ℂ` for some `n : ℕ`, equipped with the Euclidean
  subspace topology inherited from `Fin n → ℂ`. Over `ℂ`, every integral finite-type affine
  `ℂ`-scheme is isomorphic to `Spec (MvPolynomial (Fin n) ℂ ⧸ I)` for a prime ideal `I`, and its
  `ℂ`-points with the analytic topology are canonically homeomorphic to
  `MvPolynomial.zeroLocus ℂ I`.
- `Suspension X` is the standard unreduced topological suspension of a topological space `X`,
  defined as the quotient of `Bool ⊕ (X × unitInterval)` identifying `(x, 0)` with the south pole
  `Sum.inl false` and `(x, 1)` with the north pole `Sum.inl true`, with the quotient topology. For
  every nonempty `X` (including every `zeroLocus ℂ I` with `I.IsPrime` by Hilbert's
  Nullstellensatz), this is canonically homeomorphic to `(X × unitInterval) / ~` collapsing
  `X × {0}` and `X × {1}` to distinct points.
- Homotopy equivalence is Mathlib's `ContinuousMap.HomotopyEquiv`.
-/

namespace OMA.S_mo_401200

/-- Equivalence-generating relation for the unreduced topological suspension of `X`:
identifies `(x, 0)` with the south pole `Sum.inl false` and `(x, 1)` with the north pole
`Sum.inl true`. -/
inductive SuspensionRel (X : Type*) :
    Bool ⊕ (X × unitInterval) → Bool ⊕ (X × unitInterval) → Prop
  | south (x : X) : SuspensionRel X (Sum.inr (x, 0)) (Sum.inl false)
  | north (x : X) : SuspensionRel X (Sum.inr (x, 1)) (Sum.inl true)

/-- The unreduced topological suspension of a topological space `X`, equipped with the quotient
topology. -/
def Suspension (X : Type*) : Type _ :=
  Quot (SuspensionRel X)

instance instTopologicalSpaceSuspension (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (Suspension X) :=
  instTopologicalSpaceQuot

/-- Affirmative answer to MathOverflow 401200: for every complex affine variety `X = V(I) ⊆ ℂⁿ`
(`I` prime), there exists a complex affine variety `Y = V(J) ⊆ ℂᵐ` (`J` prime) homotopy equivalent
to the unreduced topological suspension `Suspension X`. -/
theorem main :
    ∀ (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)), I.IsPrime →
      ∃ (m : ℕ) (J : Ideal (MvPolynomial (Fin m) ℂ)), J.IsPrime ∧
        Nonempty (ContinuousMap.HomotopyEquiv
          (MvPolynomial.zeroLocus ℂ J)
          (Suspension (MvPolynomial.zeroLocus ℂ I))) := by
  sorry

end OMA.S_mo_401200
