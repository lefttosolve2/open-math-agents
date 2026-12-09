import OMAStatements.S_mo_275129

-- Reduction mo-275129.R1 of Tiling of polygons in $\mathbb{R}^2$ by squares
-- Credit: @theopavlove
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
The target is the two-dimensional Hadwiger (Dehn) invariant of an orthogonal region.

For a rectangle `c` and two `ℚ`-linear functionals `a b : ℝ →ₗ[ℚ] ℝ` write
`B c a b = a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b)`; this is the
determinant of the two vectors `(a w, b w)` and `(a h, b h)` spanned by the images of the two
side lengths, hence alternating in the sides of the rectangle. Two facts about `B` give the
target:

* `H1` (the difficulty) — the sum over a rectangular decomposition depends only on the covered
  region counted with multiplicity. This is Hadwiger's theorem that the alternating `ℚ`-bilinear
  area is a valuation on finite unions of rectangles: refine both decompositions by the grid of
  all `x`- and `y`-coordinates, expand each rectangle over the cells it contains, and use that
  `a` and `b` are additive, so `B` is bi-additive and telescopes over the grid. It is strictly
  stronger than the target: neither side has to consist of squares.
* `H2` — a rectangle whose sides are equal contributes `0`, because an alternating form dies on
  `(v, v)`.

`main` composes them; that composition is the whole of the remaining work once `H1` and `H2`
are available. Note that the target's multiplicity convention (`cover` counts a half-open cell
`(l, r] × (b, t]`) is what makes `H1` an equality of *sums*, not of cardinalities.
-/

namespace OMA.R_mo_275129_R1

open OMA.S_mo_275129

/-- The alternating area sum only depends on the covered region, counted with multiplicity. -/
def H1 : Prop :=
  ∀ (R S : Finset Rect), (∀ x y, cover R x y = cover S x y) →
    ∀ a b : ℝ →ₗ[ℚ] ℝ,
      ∑ c ∈ R, (a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b)) =
        ∑ c ∈ S, (a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b))

/-- A single rectangle with equal side lengths contributes nothing to the alternating sum. -/
def H2 : Prop :=
  ∀ c : Rect, c.r - c.l = c.t - c.b → ∀ a b : ℝ →ₗ[ℚ] ℝ,
    a (c.r - c.l) * b (c.t - c.b) - b (c.r - c.l) * a (c.t - c.b) = 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_275129.main := by
  intro h1 h2 R S hcov hsq a b
  rw [h1 R S hcov a b]
  exact Finset.sum_eq_zero fun c hc => h2 c (hsq c hc) a b

end OMA.R_mo_275129_R1
