import Mathlib

/-!
# The maximum number of regions cut out by `n` regular hexagrams

Source: https://oeis.org/A386477

A386477 is `a(0) = 1` and `a(n) = 2 (6n² - 3n + 1)` for `n ≥ 1`. The entry defines a regular
hexagram of radius `R` as follows: place six equally spaced points `P_0, ..., P_5` on a circle of
radius `R` and draw the segments `P_0 P_2 P_4 P_0` and `P_1 P_3 P_5 P_1`. Theorem 1 of the entry
states that `a(n)` is the maximum number of regions into which the plane can be divided by `n`
regular hexagrams with the same radius and the same center. Conjecture 2 of the entry states that
`a(n)` is the maximum number of regions into which the plane can be divided by `n` regular
hexagrams with any radii and any centers. The entry gives a construction attaining `a(n)`: take
`6n` equally spaced points on a circle and draw the hexagrams starting at `P_0, ..., P_{n-1}`.
The entry cites Cutler, Karlsson and Sloane, *Cutting a Pancake with an Exotic Knife*
(arXiv:2511.15864), whose Section 14.3 states the same maximum without a separate proof.
`main` states Conjecture 2.

Conventions:
* The plane is `ℂ` with its usual topology. A regular hexagram is given by its center `c`, its
  radius `r > 0` and the angle `θ` of its first point, so that `P_j = c + r e^{i(θ + jπ/3)}`.
  The angle is free because the six points may sit anywhere on the circle, and the hexagrams in
  the construction of the entry have different angles.
* The hexagram is the union of the six closed segments `P_j P_{j+2}`, indices taken modulo `6`
  (the exponential is `2π i`-periodic, so `P_6 = P_0` and `P_7 = P_1` literally). These are the
  sides of the two triangles `P_0 P_2 P_4` and `P_1 P_3 P_5`.
* The regions are the connected components of the complement of the union of the hexagrams,
  counted in `ℕ∞`; the exterior region is included, as in the entry. Hexagrams may overlap or
  coincide, which only lowers the count.
* `main` covers every `n ≥ 0`; for `n = 0` there are no hexagrams and the whole plane is one
  region, matching `a(0) = 1`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_oeis_a386477

open Complex

/-- The point `P_j = c + r e^{i(θ + jπ/3)}` of the regular hexagram with center `c`, radius `r`
and first angle `θ`. -/
noncomputable def vertex (c : ℂ) (r θ : ℝ) (j : ℕ) : ℂ :=
  c + (r : ℂ) * exp (((θ + (j : ℝ) * Real.pi / 3 : ℝ) : ℂ) * I)

/-- The regular hexagram: the union of the six segments `P_j P_{j+2}`, indices modulo `6`. -/
noncomputable def hexagram (c : ℂ) (r θ : ℝ) : Set ℂ :=
  ⋃ j ∈ Finset.range 6, segment ℝ (vertex c r θ j) (vertex c r θ (j + 2))

/-- The number of regions into which `S` divides the plane: the number of connected components
of its complement. -/
noncomputable def regions (S : Set ℂ) : ℕ∞ :=
  ENat.card (ConnectedComponents (Sᶜ : Set ℂ))

/-- The sequence A386477. -/
def a (n : ℕ) : ℕ :=
  if n = 0 then 1 else 2 * (6 * n ^ 2 - 3 * n + 1)

theorem main : ∀ n : ℕ,
    IsGreatest {k : ℕ∞ | ∃ (c : Fin n → ℂ) (r θ : Fin n → ℝ), (∀ i, 0 < r i) ∧
      k = regions (⋃ i, hexagram (c i) (r i) (θ i))} (a n : ℕ∞) := by
  sorry

end OMA.S_oeis_a386477
