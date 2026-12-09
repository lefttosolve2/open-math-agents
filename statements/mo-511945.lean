import Mathlib

/-!
# Is $H^3(k,\mathbb{Z})$ trivial?

Source: https://mathoverflow.net/questions/511945
Credit: @nlhoahiep

Question, as the source states it: "Let $k$ be a number field. Is the Galois cohomology group
$H^3(k,\mathbb{Z})$ trivial?"

Conventions (standard readings, none stated otherwise in the source):
* A number field is encoded by Mathlib's `NumberField k` class (a field of characteristic zero
  that is finite-dimensional over `ℚ`). Every number field is finite-dimensional over `ℚ` and
  hence countable (in fact isomorphic to a subfield of `ℂ : Type`), so quantifying over
  `k : Type` loses no generality.
* The absolute Galois group of `k` is `Field.absoluteGaloisGroup k`, defined as
  `AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k` equipped with the Krull topology. Since `k` has
  characteristic zero, `AlgebraicClosure k` is separable over `k`, so this is the profinite
  absolute Galois group `G_k = Gal(k̄/k)`.
* The coefficient module `ℤ` carries its default discrete topology in Mathlib and the trivial
  `G_k`-action, `TopRep.of (ContRepresentation.trivial ℤ (Field.absoluteGaloisGroup k) ℤ)`.
* The Galois cohomology group `H^3(k, ℤ)` is Mathlib's `continuousCohomology 3` of this
  topological representation, defined as the 3rd cohomology of the homogeneous continuous cochain
  complex. Since `G_k` is profinite (in particular compact Hausdorff) and `ℤ` is discrete, this
  coincides with continuous cochain cohomology `H^3_cont(G_k, ℤ) ≅ lim_{L/k} H^3(Gal(L/k), ℤ)`.
* Triviality of the group is expressed as `Subsingleton` of its underlying type (since it is an
  abelian group and thus nonempty, `Subsingleton` is equivalent to every element being `0`).

`main` states the positive answer.
-/

namespace OMA.S_mo_511945

theorem main :
    ∀ (k : Type) [Field k] [NumberField k],
      Subsingleton
        (continuousCohomology 3
          (TopRep.of (ContRepresentation.trivial ℤ (Field.absoluteGaloisGroup k) ℤ))) := by
  sorry

end OMA.S_mo_511945
