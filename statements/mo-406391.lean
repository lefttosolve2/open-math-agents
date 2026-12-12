import Mathlib

/-!
# Randomized straightedge and compass construction

Source: https://mathoverflow.net/questions/406391
Credit: @rochefall

Choose two distinct marked points uniformly at each stage. Ordered pairs are
used below, so each unordered pair is represented twice. Curves are sets of
points, so coincident curves are counted once and do not generate an entire
curve of intersection points. The law is specified by the probabilities of
finite histories. This states the main question about all constructible points.
-/

noncomputable section

open MeasureTheory
open scoped Classical ENNReal

namespace OMA.S_mo_406391

abbrev Point := ℝ × ℝ
abbrev Curve := Set Point

def squaredDistance (a b : Point) : ℝ := (a.1-b.1)^2 + (a.2-b.2)^2

def line (a b : Point) : Curve :=
  {p | ∃ t : ℝ, p = (a.1+t*(b.1-a.1), a.2+t*(b.2-a.2))}

def circle (center through : Point) : Curve :=
  {p | squaredDistance p center = squaredDistance through center}

def curvesFrom (a b : Point) : Finset Curve := {line a b, circle a b, circle b a}

def intersections (curves : Set Curve) : Set Point :=
  {p | ∃ a ∈ curves, ∃ b ∈ curves, a ≠ b ∧ p ∈ a ∧ p ∈ b}

def allCurves (points : Set Point) : Set Curve :=
  {c | ∃ a ∈ points, ∃ b ∈ points, a ≠ b ∧ c ∈ curvesFrom a b}

def seed : Finset Point := {(0, 0), (0, 1)}

/-- The least set containing the two initial points and closed under the
    ordinary, unrestricted straightedge and compass intersections. -/
def constructible : Set Point :=
  {p | ∀ points : Set Point, (↑seed : Set Point) ⊆ points →
    intersections (allCurves points) ⊆ points → p ∈ points}

structure State where
  marked : Finset Point
  drawn : Finset Curve

instance : MeasurableSpace State := ⊤

abbrev Path := ℕ → State

def initial : State := ⟨seed, ∅⟩

def eligible (state : State) : Finset (Point × Point) :=
  (state.marked.product state.marked).filter fun pair => pair.1 ≠ pair.2

def advances (state : State) (pair : Point × Point) (next : State) : Prop :=
  next.drawn = state.drawn ∪ curvesFrom pair.1 pair.2 ∧
  (↑next.marked : Set Point) = (↑state.marked : Set Point) ∪ intersections ↑next.drawn

def transition (state next : State) : ℝ≥0∞ :=
  (((eligible state).filter fun pair => advances state pair next).card : ℝ≥0∞) /
    ((eligible state).card : ℝ≥0∞)

def historyEvent (t : ℕ) (history : Fin (t+1) → State) : Set Path :=
  {path | ∀ i : Fin (t+1), path i.val = history i}

def IsUniformConstruction (μ : Measure Path) : Prop :=
  μ {path | path 0 = initial} = 1 ∧
  ∀ (t : ℕ) (history : Fin (t+1) → State) (next : State),
    μ (historyEvent t history ∩ {path | path (t+1) = next}) =
      μ (historyEvent t history) * transition (history (Fin.last t)) next

theorem main : ∀ (μ : Measure Path) [IsProbabilityMeasure μ],
    IsUniformConstruction μ →
      μ {path | ∀ p ∈ constructible, ∃ t : ℕ, p ∈ (path t).marked} = 1 := by
  sorry

end OMA.S_mo_406391
