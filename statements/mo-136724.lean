import Mathlib

/-!
# Discrete Isoperimetric Problem in the Hyperbolic Plane

Source: https://mathoverflow.net/questions/136724
Credit: @SirMacke

The question fixes `μ = (μ₁, …, μₙ) ∈ ℕⁿ` and the "perimeter function"
`ρ_μ(α₁, …, αₙ) = ∑ⱼ (perimeter of the regular hyperbolic μⱼ-gon of area αⱼ)`, on positive areas
with `∑ αⱼ = 2π(2g - 2)` (the area of a closed hyperbolic surface of genus `g`).
In the special case `n = (∑ⱼ μⱼ)/4 - 2g + 2`, the asker conjectures that "the naive guess is right;
that is, that the perimeter is optimized by a single regular, right-angled (8g-4)-gon"
(all the area in one polygon: since the areas are positive, this is the infimum of `ρ_μ`).
We state the conjecture as: `ρ_μ(α)` is never smaller than the perimeter of the regular right-angled
`(8g-4)`-gon, whose area is exactly `2π(2g - 2)`.

Conventions (standard reading):
* the hyperbolic plane has curvature `-1` (so that a genus `g` surface has area `2π(2g-2)`);
  hyperbolic surfaces need `g ≥ 2`;
* a polygon has at least `3` sides, and a regular hyperbolic `k`-gon of area `a` exists exactly when
  `0 < a < (k - 2)π`, so these are the domain of `ρ_μ`;
* a regular hyperbolic `k`-gon of area `a` has interior angle `θ = ((k - 2)π - a)/k`
  (Gauss–Bonnet) and side `s` with `cosh (s/2) = cos (π/k) / sin (θ/2)` (right triangle formed by the
  center, a vertex and the midpoint of a side), so its perimeter is
  `2k · arcosh (cos (π/k) / sin (((k - 2)π - a)/(2k)))`;
* the relation `n = (∑ μⱼ)/4 - 2g + 2` is written without division as `4n = ∑ μⱼ - 8g + 8` in `ℤ`.
-/

namespace OMA.S_mo_136724

open Real

/-- The perimeter of the regular `k`-gon of area `a` in the hyperbolic plane of curvature `-1`. -/
noncomputable def regularPolygonPerimeter (k : ℕ) (a : ℝ) : ℝ :=
  2 * k * arcosh (cos (π / k) / sin (((k - 2) * π - a) / (2 * k)))

/-- The perimeter function `ρ_μ(α) = ∑ⱼ perimeter of the regular `μⱼ`-gon of area `αⱼ`. -/
noncomputable def rho {n : ℕ} (μ : Fin n → ℕ) (α : Fin n → ℝ) : ℝ :=
  ∑ j, regularPolygonPerimeter (μ j) (α j)

theorem main :
    ∀ (g : ℕ), 2 ≤ g →
    ∀ (n : ℕ) (μ : Fin n → ℕ), (∀ j, 3 ≤ μ j) →
      4 * (n : ℤ) = (∑ j, (μ j : ℤ)) - 8 * g + 8 →
    ∀ α : Fin n → ℝ, (∀ j, 0 < α j) → (∀ j, α j < ((μ j : ℝ) - 2) * π) →
      ∑ j, α j = 2 * π * (2 * g - 2) →
      regularPolygonPerimeter (8 * g - 4) (2 * π * (2 * g - 2)) ≤ rho μ α := by
  sorry

end OMA.S_mo_136724
