import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.ConditionalProbability

/-!
# Stabbing disks in space, or: Galactic alignment

Source: https://mathoverflow.net/questions/287933
We formalize the linear growth rate of the expected maximum number of unit-radius disks in
3-dimensional Euclidean space pierced by a single line, when n disk centers are chosen uniformly
at random in the ball of radius R > 1 and unit normal vectors are chosen uniformly at random on
the unit sphere, independently across all n disks.
-/

namespace OMA.S_mo_287933

open MeasureTheory ProbabilityTheory

/-- 3-dimensional Euclidean space. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit sphere in `Space3`. -/
abbrev UnitSphere : Type := Metric.sphere (0 : Space3) 1

/-- A line through `p` with direction `v` pierces the unit disk centered at `d.1` with unit
normal `d.2`. -/
def Pierces (d : Space3 × UnitSphere) (p v : Space3) : Prop :=
  ∃ t : ℝ, inner ℝ (p + t • v - d.1) (d.2 : Space3) = 0 ∧ ‖p + t • v - d.1‖ ≤ 1

/-- Number of disks in `ω` pierced by the line through `p` with direction `v`. -/
noncomputable def linePiercings {n : ℕ} (ω : Fin n → Space3 × UnitSphere) (p v : Space3) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => Pierces (ω i) p v).card

/-- Maximum number of disks in `ω` pierced by any line in `Space3`. -/
noncomputable def maxPiercings {n : ℕ} (ω : Fin n → Space3 × UnitSphere) : ℕ :=
  sSup {k : ℕ | ∃ p v : Space3, v ≠ 0 ∧ linePiercings ω p v = k}

/-- Uniform distribution for a single disk with center in the ball of radius `R` and unit normal
on the unit sphere. -/
noncomputable def diskMeasure (R : ℝ) : Measure (Space3 × UnitSphere) :=
  (volume[|Metric.ball (0 : Space3) R]).prod (volume.toSphere[|Set.univ])

/-- Joint distribution of `n` i.i.d. random unit disks in the ball of radius `R`. -/
noncomputable def diskSystemMeasure (R : ℝ) (n : ℕ) :
    Measure (Fin n → Space3 × UnitSphere) :=
  Measure.pi fun _ => diskMeasure R

/-- For any fixed `R > 1`, the expected maximum number of disks pierced by a single line grows
linearly in `n`. -/
theorem main :
    ∀ R : ℝ, 1 < R →
      ∃ c : ℝ, 0 < c ∧
        ∀ n : ℕ,
          c * (n : ℝ) ≤ ∫ ω, (@maxPiercings n ω : ℝ) ∂(diskSystemMeasure R n) ∧
          ∫ ω, (@maxPiercings n ω : ℝ) ∂(diskSystemMeasure R n) ≤ (n : ℝ) := by
  sorry

end OMA.S_mo_287933
