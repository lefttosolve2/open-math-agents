import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.NumberTheory.Real.Irrational

/-!
# Limiting distribution of the random walk from an irrational rotation

Source: https://mathoverflow.net/questions/191486 (Jisang Yoo).
Credit: @MortisQAQ

We use a uniform phase in the unit interval to sample Haar measure on the circle.
The continuous path space has its compact-open topology. The statement gives the
negative answer to both questions. A nontrivial limiting law means a law that
is not concentrated on a single path.
-/

namespace OMA.S_mo_191486

open Filter MeasureTheory
open scoped BigOperators NNReal Topology unitInterval

abbrev WalkPath := C(ℝ≥0, ℝ)

local instance : MeasurableSpace WalkPath := borel WalkPath

local instance : BorelSpace WalkPath := ⟨rfl⟩

/-- The source includes both endpoints of the positive semicircle. -/
noncomputable def increment (x : ℝ) : ℝ :=
  if Int.fract x ≤ 1 / 2 then 1 else -1

/-- Interpolate the sums linearly between successive integer times. -/
noncomputable def walk (α x s : ℝ) : ℝ :=
  let n : ℕ := ⌊s⌋₊
  (∑ k ∈ Finset.range n, increment (x + (k : ℝ) * α)) +
    (s - (n : ℝ)) * increment (x + (n : ℝ) * α)

/-- The law of the path at time scale N and space scale a. -/
def IsWalkLaw (α : ℝ) (N : ℕ) (a : ℝ) (P : ProbabilityMeasure WalkPath) : Prop :=
  ∃ B : I → WalkPath, Measurable B ∧
    (∀ (x : I) (t : ℝ≥0), B x t = walk α (x : ℝ) ((t : ℝ) * N) / a) ∧
    (P : Measure WalkPath) = Measure.map B volume

/-- Existence of a nondegenerate full-sequence weak limit for this angle. -/
def HasNontrivialLimit (α : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ N, 0 < a N) ∧ Monotone a ∧ Tendsto a atTop atTop ∧
    ∃ P : ℕ → ProbabilityMeasure WalkPath, (∀ N, IsWalkLaw α N (a N) (P N)) ∧
      ∃ μ : ProbabilityMeasure WalkPath, Tendsto P atTop (𝓝 μ) ∧
        ∀ γ : WalkPath, (μ : Measure WalkPath) ≠ Measure.dirac γ

theorem main : ∀ α : ℝ, Irrational α → ¬ HasNontrivialLimit α := by
  sorry

end OMA.S_mo_191486
