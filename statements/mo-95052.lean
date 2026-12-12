import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Topology.Connected.Basic

/-!
# On randomly colored random chords

Source: https://mathoverflow.net/questions/95052 (Christian Hirsch)
Credit: @maxkrut

We use the equal color probabilities in the author's simulation comment.
Sides are closed, so consecutive black edges meet at their shared vertex.
An inequality that only touches a vertex contributes no colored edge.
-/

namespace OMA.S_mo_95052

open MeasureTheory ProbabilityTheory

noncomputable section

abbrev Point := ℝ × ℝ
abbrev Draw := ℝ × ℝ × ℝ

/-- A closed half-plane given by an affine function ≤ 0, with its edge color. -/
structure Side where
  eval : Point → ℝ
  black : Bool

abbrev Polygon := List Side

def square : Polygon :=
  [⟨fun x => x.1 - 1/2, false⟩, ⟨fun x => -x.1 - 1/2, false⟩,
   ⟨fun x => x.2 - 1/2, true⟩, ⟨fun x => -x.2 - 1/2, true⟩]

def region (p : Polygon) : Set Point :=
  {x | ∀ s ∈ p, s.eval x ≤ 0}

/-- The union of the nondegenerate black boundary segments. -/
def blackBoundary (p : Polygon) : Set Point :=
  {x | x ∈ region p ∧ ∃ s ∈ p, s.black = true ∧ s.eval x = 0 ∧
    ∃ y ∈ region p, y ≠ x ∧ s.eval y = 0}

/-- The coordinates of a draw are normal angle, signed distance and color seed. -/
def offset (d : Draw) (x : Point) : ℝ :=
  Real.cos d.1 * x.1 + Real.sin d.1 * x.2 - d.2.1

def hitsSquare : Set Draw :=
  {d | d.1 ∈ Set.Ico 0 Real.pi ∧ d.2.2 ∈ Set.Ico 0 1 ∧
    ∃ x ∈ region square, offset d x = 0}

/-- Restrict invariant line measure dθ dt to lines hitting the square and
normalize. The independent uniform third coordinate gives a fair color. -/
def drawLaw : Measure Draw :=
  (volume hitsSquare)⁻¹ • (volume.restrict hitsSquare)

def sideOf (d : Draw) (flip : Bool) : Side :=
  ⟨fun x => if flip then -offset d x else offset d x, decide (d.2.2 < 1/2)⟩

/-- One shared line clips every surviving polygon. Strict feasibility discards
empty and lower-dimensional pieces, including the empty side of a missed cut. -/
def advance (d : Draw) (live : Set Polygon) : Set Polygon :=
  {q | (∃ p ∈ live, ∃ flip : Bool, q = sideOf d flip :: p) ∧
    (∃ x : Point, ∀ s ∈ q, s.eval x < 0) ∧ ¬ IsConnected (blackBoundary q)}

def remaining (draws : ℕ → Draw) : ℕ → Set Polygon
  | 0 => {square}
  | n + 1 => advance (draws n) (remaining draws n)

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Ω → Draw), (∀ n, Measurable (X n)) → iIndepFun X μ →
    (∀ n, μ.map (X n) = drawLaw) →
    ∀ᵐ ω ∂μ, ∃ n : ℕ, remaining (fun j => X j ω) n = ∅ := by
  sorry

end

end OMA.S_mo_95052
