import Mathlib

/-!
# Retractions onto the reduction of a curve with an embedded point

Source: https://mathoverflow.net/questions/361417

The question. Let X be an affine, irreducible, generically reduced complex scheme of
positive dimension (one may take dimension one) whose reduction X_red is nonsingular,
and suppose X has an embedded point. (1) Can there be a morphism X to X_red whose
composite with the closed immersion X_red to X is the identity of X_red? (2) When such a
retraction exists, does the structure sheaf of X split, as a module over the structure
sheaf of X_red, as that sheaf plus a nilpotent ideal?

Encoding. Everything is affine, so X = Spec A for a commutative complex algebra A.
* Part (1) is an existence statement. A is of finite type over the complex numbers.
  Irreducible: the nilradical of A is prime. Positive dimension: 0 < ringKrullDim A.
  Generically reduced: some element f that is not nilpotent has a reduced localization
  A_f (for noetherian A this is the same as reducedness at the generic point).
  Embedded point: a maximal ideal m of A, different from the nilradical (the generic
  point), is an associated prime of A (Mathlib's associated primes; for noetherian
  rings this is the usual notion, m = Ann(x) for some x in A).
  Nonsingular reduction: A modulo its nilradical is smooth over the complex numbers.
  Retraction: a complex algebra map s from A modulo its nilradical to A whose composite
  with the quotient map is the identity (this is the morphism X to X_red).
* Part (2) is stated for any noetherian ring A with a ring section s of the quotient map
  A to A_red: there is a nilpotent ideal I of A such that the map
  (r, i) to s r + i from A_red times I to A is bijective and A_red-linear, where A_red
  acts on A through s. This is the splitting O_X = O_{X_red} plus I of
  O_{X_red}-modules.

MathOverflow status: settled in the comments (no posted answer): the example
C[x,y]/(xy, y^2) (a line with an embedded point at the origin) has such a retraction,
and the splitting in (2) holds for trivial reasons.

Credit: @mjkang-estrella
-/

namespace OMA.S_mo_361417

theorem main :
    (∃ (A : Type) (_ : CommRing A) (_ : Algebra ℂ A),
      Algebra.FiniteType ℂ A ∧
      (nilradical A).IsPrime ∧
      0 < ringKrullDim A ∧
      (∃ f : A, ¬ IsNilpotent f ∧ IsReduced (Localization.Away f)) ∧
      (∃ m : Ideal A, m.IsMaximal ∧ m ∈ associatedPrimes A A ∧ m ≠ nilradical A) ∧
      Algebra.Smooth ℂ (A ⧸ nilradical A) ∧
      ∃ s : (A ⧸ nilradical A) →ₐ[ℂ] A,
        (Ideal.Quotient.mkₐ ℂ (nilradical A)).comp s = AlgHom.id ℂ (A ⧸ nilradical A)) ∧
    (∀ (A : Type) [CommRing A] [IsNoetherianRing A] (s : (A ⧸ nilradical A) →+* A),
      (Ideal.Quotient.mk (nilradical A)).comp s = RingHom.id (A ⧸ nilradical A) →
      ∃ I : Ideal A, IsNilpotent I ∧
        Function.Bijective (fun p : (A ⧸ nilradical A) × I => s p.1 + (p.2 : A)) ∧
        ∀ (r : A ⧸ nilradical A) (p : (A ⧸ nilradical A) × I),
          s (r * p.1) + s r * (p.2 : A) = s r * (s p.1 + (p.2 : A))) := by
  sorry

end OMA.S_mo_361417
