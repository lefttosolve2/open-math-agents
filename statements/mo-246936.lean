import Mathlib

/-!
# Generalizing the fundamental theorem of projective geometry

Source: https://mathoverflow.net/questions/246936
Credit: @aysms

The fundamental theorem of projective geometry says that a bijection of real projective
`n`-space taking projective lines to projective lines is induced by an invertible linear map of
`ℝ^(n+1)`. The question: is a bijection (or a homeomorphism) from an open convex subset of `ℝ^n`
to itself that sends line segments to line segments the restriction of a projective
transformation? The yes/no question is stated here in the affirmative.

Conventions.
* As in the theorem being generalized, `n ≥ 2`. (For `n = 1` every increasing bijection of an
  open interval sends segments to segments, and most of them are not projective.)
* `ℝ^n` is `Fin n → ℝ`. "Sends line segments to line segments" is read literally: the image of
  the closed segment `[a, b]` (which lies in the set, by convexity) is a closed segment `[c, d]`.
* A projective transformation is given by an invertible linear map `A` of `ℝ^(n+1)`; in the affine
  chart `x ↦ (x, 1)` it acts by `x ↦ (A(x,1))_{0..n-1} / (A(x,1))_n`. "`f` is the restriction of
  a projective transformation" means: for every `x` in the set, the last coordinate of `A(x,1)` is
  nonzero (the image is in the affine chart) and `f x` is that point.
* The bijection version is stated; the homeomorphism version is the special case.
-/

namespace OMA.S_mo_246936

/-- The homogeneous coordinates `(x, 1) ∈ ℝ^(n+1)` of `x ∈ ℝ^n`. -/
def homogenize {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) x 1

/-- The point `(v₀ / vₙ, …, v_{n-1} / vₙ) ∈ ℝ^n` of the affine chart. -/
noncomputable def dehomogenize {n : ℕ} (v : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => v (Fin.castSucc i) / v (Fin.last n)

/-- On `U`, `f` is the restriction of the projective transformation induced by some invertible
linear map `A` of `ℝ^(n+1)`. -/
def IsRestrictionOfProjective {n : ℕ} (U : Set (Fin n → ℝ)) (f : (Fin n → ℝ) → Fin n → ℝ) :
    Prop :=
  ∃ A : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin (n + 1) → ℝ), ∀ x ∈ U,
    A (homogenize x) (Fin.last n) ≠ 0 ∧ f x = dehomogenize (A (homogenize x))

/-- For `n ≥ 2`, a bijection of an open convex `U ⊆ ℝ^n` onto itself that sends every line
segment in `U` onto a line segment is the restriction of a projective transformation. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ∀ U : Set (Fin n → ℝ), IsOpen U → Convex ℝ U →
      ∀ f : (Fin n → ℝ) → Fin n → ℝ, Set.BijOn f U U →
        (∀ a ∈ U, ∀ b ∈ U, ∃ c d : Fin n → ℝ, f '' segment ℝ a b = segment ℝ c d) →
        IsRestrictionOfProjective U f := by
  sorry

end OMA.S_mo_246936
