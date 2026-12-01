import Mathlib

/-!
# Is the heart curve a catacaustic?

Source: https://mathoverflow.net/questions/464148

The question asks whether there is a plane curve (a mirror) and a point light source whose
catacaustic, the envelope of the reflected rays, is the heart curve
`(x² + y² − 1)³ = x² y³`. Only this existence question is stated here; the question's request
for a general method is not formalised.

## Reading of the question

* Points are `ℝ × ℝ`; dot and cross products are written out (the sup norm plays no role).
* The **mirror** is one **simple arc** `C : ℝ → ℝ × ℝ` on a parameter interval `[a, b]`:
  continuous and injective on `[a, b]` (it never crosses or retraces itself), and `C²` with
  nonzero velocity away from finitely many parameters. What is and is not required:
  - corners are allowed (the heart has inflection points, where a smooth mirror would have to
    be singular or grazing, so some non-smoothness is plausibly necessary);
  - the arc is not required to be closed;
  - straight pieces of a mirror have no real caustic points (their reflected rays meet only
    behind them), so straight parts of the arc contribute nothing to the catacaustic.
  It does **not** assert that a single smooth (corner-free) mirror exists.
* The **light source** is a point `L` (not a parallel beam).
* The **reflected ray** at a mirror point `C t` (light from `L`, `C t ≠ L`) has direction
  `refl (C t - L) (C' t)`: the incoming direction mirrored in the tangent line.
* The **catacaustic** is the envelope of the reflected rays: the closure of the set of
  characteristic points `x`, the solutions of `F(x,t) = 0`, `∂ₜF(x,t) = 0` with
  `F(x,t) = (x − C t) × r t`, over parameters where the family is non-degenerate
  (`r t × r' t ≠ 0`, so the characteristic point is unique). This is the standard
  discriminant envelope restricted to regular parameters; limit points (such as cusps) belong
  to it through the closure.
* Only the **real** caustic counts: a characteristic point must lie on the forward reflected
  ray (`0 ≤ (x − C t) · r t`), not on its backward extension behind the mirror. This departs
  from the classical catacaustic (the envelope of the full reflected lines, virtual branches
  included); it follows the source's wording about light rays, and it is what makes straight
  connecting pieces contribute nothing.
* So, in effect, `main` says the heart is the closure of finitely many real caustic arcs of
  smooth mirror pieces lit by one point source, the pieces chained into one simple arc by
  straight connectors. Only the positive direction is stated; the negation of `main` would be
  much stronger than a "no" to the question.
* As in the classical definition, rays are not occluded: incoming and reflected rays may cross
  other parts of the mirror, the mirror reflects on both sides, and multiple reflections are
  ignored.
-/

namespace OMA.S_mo_464148

/-- Euclidean dot product on `ℝ × ℝ`. -/
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2

/-- Planar cross product (signed area) on `ℝ × ℝ`. -/
def cross (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Reflection of `d` in the line spanned by `T`. -/
noncomputable def refl (d T : ℝ × ℝ) : ℝ × ℝ := (2 * dot d T / dot T T) • T - d

/-- The heart curve `(x² + y² − 1)³ = x² y³`. -/
def heart : Set (ℝ × ℝ) := {p | (p.1 ^ 2 + p.2 ^ 2 - 1) ^ 3 = p.1 ^ 2 * p.2 ^ 3}

/-- Direction of the reflected ray at parameter `s` of the curve `C`, light source `L`. -/
noncomputable def rayDir (C : ℝ → ℝ × ℝ) (L : ℝ × ℝ) (s : ℝ) : ℝ × ℝ :=
  refl (C s - L) (deriv C s)

/-- `x` is the characteristic point of the reflected-ray family of `C` at the regular,
non-degenerate parameter `t`. -/
def IsCharPoint (C : ℝ → ℝ × ℝ) (L : ℝ × ℝ) (t : ℝ) (x : ℝ × ℝ) : Prop :=
  C t ≠ L ∧ deriv C t ≠ 0 ∧
  cross (rayDir C L t) (deriv (rayDir C L) t) ≠ 0 ∧
  cross (x - C t) (rayDir C L t) = 0 ∧
  cross (x - C t) (deriv (rayDir C L) t) - cross (deriv C t) (rayDir C L t) = 0

/-- A real characteristic point: on the forward reflected ray. -/
def IsRealCharPoint (C : ℝ → ℝ × ℝ) (L : ℝ × ℝ) (t : ℝ) (x : ℝ × ℝ) : Prop :=
  IsCharPoint C L t x ∧ 0 ≤ dot (x - C t) (rayDir C L t)

/-- A mirror: one simple arc, continuous and injective on `[a, b]`, `C²` and regular away from
finitely many parameters (corners). -/
structure Mirror where
  C : ℝ → ℝ × ℝ
  a : ℝ
  b : ℝ
  F : Set ℝ
  hab : a < b
  finite : F.Finite
  cont : ContinuousOn C (Set.Icc a b)
  inj : Set.InjOn C (Set.Icc a b)
  smooth : ContDiffOn ℝ 2 C (Set.Ioo a b \ F)
  regular : ∀ t ∈ Set.Ioo a b \ F, deriv C t ≠ 0

/-- The catacaustic of the mirror `M` for the point source `L`. -/
def catacaustic (M : Mirror) (L : ℝ × ℝ) : Set (ℝ × ℝ) :=
  closure {x | ∃ t ∈ Set.Ioo M.a M.b \ M.F, IsRealCharPoint M.C L t x}

/-- The heart curve is the real catacaustic of some simple, piecewise `C²` mirror arc (corners
allowed) for some point light source. -/
theorem main : ∃ (M : Mirror) (L : ℝ × ℝ), catacaustic M L = heart := by
  sorry

end OMA.S_mo_464148
