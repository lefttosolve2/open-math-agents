import Mathlib

/-!
# Shortest paths to a Delaunay neighbor in planar continuum percolation

Source: https://mathoverflow.net/questions/128912
Credit: @SimonkingCat

The question asks about the graph on a homogeneous Poisson process and the
origin, with edges at Euclidean separation strictly less than one. The author
accepts the planar case and asks in the comments for a conditional moment of
order strictly greater than two. We use the suggested Delaunay-neighbor
example and quantify over measurable choices from the point configuration.

The proposed classification distinguishes fixed intensities from the critical
intensity. Failure of the universal property at criticality means that some
choice has no such moment. The exponent may depend on the intensity and choice.
-/

namespace OMA.S_mo_128912

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal unitInterval

abbrev Plane := EuclideanSpace ℝ (Fin 2)
abbrev Cell := ℤ × ℤ
abbrev Mark := unitInterval × unitInterval
abbrev CellSample := ℕ × (ℕ → Mark)
abbrev Sample := Cell → CellSample

/-- A cell has a Poisson count and an independent sequence of uniform positions. -/
noncomputable def cellLaw (lam : ℝ≥0) : Measure CellSample :=
  (poissonMeasure lam).prod
    (Measure.infinitePi (fun _ : ℕ => (volume : Measure unitInterval).prod volume))

/-- Independent copies for the integer translates of the unit square. -/
noncomputable def processLaw (lam : ℝ≥0) : Measure Sample :=
  Measure.infinitePi (fun _ : Cell => cellLaw lam)

instance (lam : ℝ≥0) : IsProbabilityMeasure (processLaw lam) := by
  unfold processLaw cellLaw
  infer_instance

/-- Translate the uniform point into its cell. Cell boundaries have probability zero. -/
def position (z : Cell) (u : Mark) : Plane :=
  !₂[(z.1 : ℝ) + (u.1 : ℝ), (z.2 : ℝ) + (u.2 : ℝ)]

/-- In each unit square keep precisely the first marks up to its Poisson count. -/
def sites (ω : Sample) : Set Plane :=
  {x | ∃ (z : Cell) (j : ℕ), j < (ω z).1 ∧ x = position z ((ω z).2 j)}

/-- The vertex set after inserting the deterministic origin. -/
def vertices (s : Set Plane) : Set Plane := insert 0 s

/-- The simple Gilbert graph on the augmented point set. -/
def gilbert (s : Set Plane) : SimpleGraph (vertices s) where
  Adj x y := x ≠ y ∧ dist (x : Plane) (y : Plane) < 1
  symm := ⟨fun x y h => ⟨h.1.symm, (dist_comm (x : Plane) y) ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The shortest hop count from zero, with infinity for every unreachable point. -/
noncomputable def hops (s : Set Plane) (y : Plane) : ℕ∞ := by
  classical
  exact if hy : y ∈ vertices s then
    (gilbert s).edist ⟨0, Set.mem_insert 0 s⟩ ⟨y, hy⟩
  else ⊤

/-- A disk has zero and the selected site as its only closest sites to its center.
This is the empty-circle criterion for a common Voronoi edge. -/
def DelaunayNeighbor (s : Set Plane) (y : Plane) : Prop :=
  y ∈ s ∧ y ≠ 0 ∧ ∃ c : Plane, dist c 0 = dist c y ∧
    ∀ z ∈ s, z ≠ 0 → z ≠ y → dist c 0 < dist c z

/-- Percolation as seen from the inserted origin. -/
def percolationEvent : Set Sample :=
  {ω | {y : Plane | hops (sites ω) y ≠ ⊤}.Infinite}

/-- The infimum of intensities giving a positive chance of an infinite origin cluster. -/
noncomputable def criticalIntensity : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∃ lam : ℝ≥0, t = (lam : ℝ≥0∞) ∧
    0 < processLaw lam percolationEvent}

/-- Connectivity of a selected point to the origin. -/
def connectionEvent (choose : Set Plane → Plane) : Set Sample :=
  {ω | hops (sites ω) (choose (sites ω)) ≠ ⊤}

/-- Finite conditional moment for every measurable choice of a Delaunay neighbor
whose connection to the origin has positive probability. -/
def neighborMomentProperty (lam : ℝ≥0) : Prop :=
  ∀ choose : Set Plane → Plane, Measurable (fun ω => choose (sites ω)) →
    (∀ᵐ ω ∂processLaw lam, DelaunayNeighbor (sites ω) (choose (sites ω))) →
    0 < processLaw lam (connectionEvent choose) →
    ∃ ε : ℝ, 0 < ε ∧
      Integrable (fun ω => ((hops (sites ω) (choose (sites ω))).toNat : ℝ) ^ (2 + ε))
        (cond (processLaw lam) (connectionEvent choose))

/-- At a fixed positive planar intensity, every measurable Delaunay-neighbor
selection with positive connection probability has a conditional moment of
order strictly greater than two exactly when the intensity is noncritical. -/
theorem main : ∀ lam : ℝ≥0, 0 < lam →
    (neighborMomentProperty lam ↔ (lam : ℝ≥0∞) ≠ criticalIntensity) := by
  sorry

end OMA.S_mo_128912
