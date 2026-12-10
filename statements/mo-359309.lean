import Mathlib

/-!
# Counting the image of a map of varieties using the trace formula

Source: https://mathoverflow.net/questions/359309
Credit: @shubhamphal

Suppose `f : X → Y` is a finite map of varieties over a finite field `𝔽_q`.
MathOverflow 359309 asks whether there is an étale constructible `ℚ_ℓ`-sheaf `ℱ` on `Y`
which counts the number of rational points of the form `f(x)` for `x` itself rational (as an
application of the Grothendieck–Lefschetz trace formula), allowing in Edit 1 to count
`deg(f)` times the number of image rational points, and asking in Edit 2 whether another
formalism of `ℚ_ℓ`-sheaves or assuming the base field is large enough (e.g. to make the
Galois group of the generic fiber constant) yields an affirmative answer.

We formalize the affirmative claim in its weakest faithful form (strengthening any disproof):
there exists a threshold `Q₀` such that over every finite field `k` of characteristic and
cardinality at least `Q₀`, for every finite free morphism `Spec B → Spec A` of smooth
geometrically integral affine varieties over `k` of positive degree `d = finrank_A B` whose
generic fiber has a geometrically integral finite Galois closure (constant Galois group),
there exists a characteristic-zero finite-dimensional graded cohomology with Frobenius action
whose alternating trace over every finite extension `E / k` of degree `r ≥ 1` equals either
`|f(X(E))|` or `d * |f(X(E))|`.
-/

open scoped TensorProduct

namespace OMA.S_mo_359309

/-- Number of `E`-rational points of `Spec A` lying in the image of `Spec B(E) → Spec A(E)`. -/
noncomputable def imagePointCount (k A B E : Type) [Field k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Field E] [Algebra k E] : ℕ :=
  Set.ncard {y : A →ₐ[k] E | ∃ x : B →ₐ[k] E, x.comp (IsScalarTower.toAlgHom k A B) = y}

/-- The generic fiber of `A → B` admits a finite Galois closure whose coordinate ring `C` is
geometrically integral over `k` (so the Galois group of the generic fiber is constant over all
extensions of `k`). -/
def HasConstantGenericGaloisGroup (k A B : Type) [Field k]
    [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
    [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] : Prop :=
  ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : Algebra k C)
    (_ : Algebra A C) (_ : Algebra B C) (_ : IsScalarTower k A C)
    (_ : IsScalarTower k B C) (_ : IsScalarTower A B C),
    (∀ (E : Type) [Field E] [Algebra k E], IsDomain (E ⊗[k] C)) ∧
    Module.Finite A C ∧
    Function.Injective (algebraMap A C) ∧
    Function.Injective (algebraMap B C) ∧
    ∃ (_ : Algebra (FractionRing A) (FractionRing C)),
      (∀ a : A,
        algebraMap (FractionRing A) (FractionRing C) (algebraMap A (FractionRing A) a) =
          algebraMap C (FractionRing C) (algebraMap A C a)) ∧
      IsGalois (FractionRing A) (FractionRing C)

/-- There is a bounded graded finite-dimensional cohomology with Frobenius action over some
characteristic-zero field `L` (covering `ℚ_ℓ`-sheaves, bounded constructible complexes, and any
other characteristic-zero trace-formula formalism) counting `c * |f(X(E))|` over every finite
extension `E / k` of degree `r ≥ 1`. -/
def HasTraceFormulaCount (k A B : Type) [Field k] [Fintype k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    (c : ℕ) : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : CharZero L)
    (m : ℕ) (V : Fin m → Type) (_ : ∀ i, AddCommGroup (V i))
    (_ : ∀ i, Module L (V i)) (_ : ∀ i, FiniteDimensional L (V i))
    (F : ∀ i, Module.End L (V i)),
    ∀ (r : ℕ), 1 ≤ r →
      ∀ (E : Type) [Field E] [Fintype E] [Algebra k E],
        Module.finrank k E = r →
        (∑ i : Fin m, ((-1 : L) ^ (i : ℕ)) * LinearMap.trace L (V i) (F i ^ r)) =
          ((c * imagePointCount k A B E : ℕ) : L)

/-- Affirmative statement of MathOverflow 359309 (including Edits 1 and 2). -/
theorem main :
    ∃ Q₀ : ℕ, ∀ (k : Type) [Field k] [Fintype k],
      Q₀ ≤ ringChar k → Q₀ ≤ Fintype.card k →
      ∀ (A B : Type) [CommRing A] [CommRing B] [IsDomain A] [IsDomain B]
        [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
        [Algebra.FiniteType k A] [Algebra.FiniteType k B]
        [Algebra.Smooth k A] [Algebra.Smooth k B],
        (∀ (E : Type) [Field E] [Algebra k E], IsDomain (E ⊗[k] A) ∧ IsDomain (E ⊗[k] B)) →
        Module.Finite A B → Module.Free A B → 0 < Module.finrank A B →
        HasConstantGenericGaloisGroup k A B →
        HasTraceFormulaCount k A B 1 ∨ HasTraceFormulaCount k A B (Module.finrank A B) := by
  sorry

end OMA.S_mo_359309
