import Mathlib

/-!
# Radial vectors at the boundary of a star-shaped domain in a space form

MathOverflow question 107748, https://mathoverflow.net/questions/107748.
Use geodesic normal coordinates centered at the star center. The chart is all
of Euclidean space in the flat and hyperbolic cases and the open ball of
radius π in the spherical case, where the antipode is outside the chart.
Shortest geodesics from the center are radial segments. The metric has
radial coefficient one and angular coefficient given by the square of the
ratio of the model sine function to the radius. A smooth defining function,
negative on the interior side, determines the outward unit normal.
-/

namespace OMA.S_mo_107748

open Set

abbrev Coord (n : ℕ) := EuclideanSpace ℝ (Fin n)

inductive SpaceForm where
  | euclidean | hyperbolic | spherical

def normalDomain (form : SpaceForm) (n : ℕ) : Set (Coord n) :=
  match form with
  | .euclidean | .hyperbolic => univ
  | .spherical => Metric.ball 0 Real.pi

noncomputable def radial {n : ℕ} (q : Coord n) : Coord n :=
  ‖q‖⁻¹ • q

noncomputable def angularFactor (form : SpaceForm) (r : ℝ) : ℝ :=
  match form with
  | .euclidean => 1
  | .hyperbolic => (Real.sinh r / r) ^ 2
  | .spherical => (Real.sin r / r) ^ 2

noncomputable def metricAt {n : ℕ} (form : SpaceForm) (q u v : Coord n) : ℝ :=
  let a := angularFactor form ‖q‖
  a * inner ℝ u v + (1 - a) * (inner ℝ (radial q) u * inner ℝ (radial q) v)

theorem main : ∀ (n : ℕ) (form : SpaceForm) (Ω : Set (Coord n)),
    IsOpen Ω → IsConnected Ω → 0 ∈ Ω → Ω ⊆ normalDomain form n →
    (∀ z ∈ Ω, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ Ω) →
    ∀ (q : Coord n), q ∈ frontier Ω → q ∈ normalDomain form n →
    ∀ (U : Set (Coord n)), IsOpen U → q ∈ U →
    ∀ (ρ : Coord n → ℝ), ContDiffOn ℝ ⊤ ρ U → ρ q = 0 →
    (∀ z ∈ U, z ∈ Ω ↔ ρ z < 0) →
    ∀ (D : Coord n →L[ℝ] ℝ), HasFDerivAt ρ D q →
    ∀ (ν : Coord n), metricAt form q ν ν = 1 →
    (∃ a : ℝ, 0 < a ∧ ∀ v, D v = a * metricAt form q ν v) →
    0 ≤ metricAt form q (radial q) ν := by
  sorry

end OMA.S_mo_107748
