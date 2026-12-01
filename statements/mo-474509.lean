import Mathlib

/-!
# Isometric Schröder-Bernstein theorem for injective Banach spaces?

Source: https://mathoverflow.net/questions/474509 (Onur Oktay, CC BY-SA 4.0).
Credit: @jeremyfo

The source: it's known that every injective Banach space is of the form `C(M)` where `M` is a
compact, Hausdorff, extremally disconnected topological space. Let `X`, `Y` be two injective
Banach spaces such that there exists an into linear isometry `i : X → Y`, and there exists an
into linear isometry `j : Y → X`. Does there exist a surjective isometry `X → Y`?

`main` states the positive answer. A counterexample is a proof of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Banach spaces are over the real numbers.
* Injective is meant isometrically (the spaces `C(M)` of the source are exactly the
  `1`-injective spaces): every bounded linear map into `X` defined on a subspace of a Banach
  space `Z` extends to all of `Z` with the same norm. The spaces `Z` range over the universe
  of `X`.
* A surjective isometry `X → Y` is taken linear (Mathlib's `≃ₗᵢ`); by the Mazur-Ulam theorem
  a surjective isometry between real Banach spaces is affine, so this loses nothing.

Status, from the source and its comments (not part of the statement): the answer is no. The
author's edit gives the pair `ℓ^∞` and `C(M₀)` with `M₀` the Gleason cover of the Cantor set;
a comment by Bill Johnson gives `ℓ_∞` and `L_∞(0,1)`.

Not stated here: the dual form of the question for extremally disconnected compact spaces.
-/

namespace OMA.S_mo_474509

universe u

/-- `X` is a `1`-injective Banach space: every bounded linear map into `X` from a subspace `W`
of a Banach space `Z` extends to `Z` without increasing the norm. -/
def IsOneInjective (X : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] : Prop :=
  ∀ (Z : Type u) [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (W : Submodule ℝ Z) (T : W →L[ℝ] X),
    ∃ S : Z →L[ℝ] X, (∀ w : W, S w = T w) ∧ ‖S‖ ≤ ‖T‖

theorem main :
    ∀ (X Y : Type u) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y],
      IsOneInjective X → IsOneInjective Y →
      Nonempty (X →ₗᵢ[ℝ] Y) → Nonempty (Y →ₗᵢ[ℝ] X) →
      Nonempty (X ≃ₗᵢ[ℝ] Y) := by
  sorry

end OMA.S_mo_474509
