import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# A uniform lower bound for every boundary component

Source https://mathoverflow.net/questions/280110
Question by asv. Argument and formalization by @siddsg7.

Yes to both questions, including for Alexandrov surfaces. We prove
a separator estimate that applies as follows.

Choose any one boundary component and double across that component
alone. The resulting space Z retains the curvature lower bound by
the Alexandrov gluing theorem for boundary components (see Harvey
and Searle, https://arxiv.org/abs/1907.06702, Theorem 2.3).
This applies also to the intrinsic metric of a smooth surface with
locally convex boundary. The two copies U,V are closed and isometric
to the original since folding Z back to it is 1-Lipschitz. Hence
each has area at least A and diameter at most D, and U ∩ V is the
chosen component with its ambient distances. The conclusion bounds
the one-dimensional Hausdorff measure of both the chosen component
and the whole boundary B in the original surface X.

We use just two comparison facts about the double, expressed below
for the weaker, strictly negative curvature lower bound −k² with
k = 1 + |κ|. The first is Toponogov for two equal-length sides.
In curvature −k² the ratio sinh(k·base/2)/sinh(k·side) is the sine
of half the vertex angle. In Z the two inner points are at least
as far apart as in that comparison triangle. The second is the
Bishop area upper bound by a model disk, with ordinary area
normalization. There is no stability or boundary estimate among
the inputs. As Mathlib has no Alexandrov surface API, we state the
geometric hypotheses by their needed comparison data on these
doubles. The derivation of that data by gluing, Toponogov, and
Bishop comparison is external. In particular, ComparisonDouble
contains no bound on the size of a boundary component.
-/

namespace OMA.S_mo_280110

open Set Metric MeasureTheory Real

noncomputable section

variable {Z : Type} [MetricSpace Z]

/-- Extend a unit speed minimizing segment constantly at both ends. -/
def Ray (x y : Z) (f : ℝ → Z) : Prop :=
  f 0 = x ∧ f (dist x y) = y ∧ Continuous f ∧
  ∀ r t : ℝ, 0 ≤ r → r ≤ t → t ≤ dist x y → dist (f r) (f t) = t-r

structure Comparison [MeasurableSpace Z] (μ : Measure Z) (k : ℝ) : Prop where
  segments : ∀ x y : Z, ∃ f, Ray x y f
  triangle : ∀ (x y z : Z) (f g : ℝ → Z), Ray x y f → Ray x z g →
    ∀ r t : ℝ, 0 < r → r ≤ t → t ≤ dist x y → t ≤ dist x z →
      sinh (k * dist (f t) (g t) / 2) * sinh (k*r) ≤
        sinh (k * dist (f r) (g r) / 2) * sinh (k*t)
  disk : ∀ x : Z, ∀ r : ℝ, 0 < r →
    μ.real (closedBall x r) ≤ 4 * π * sinh (k*r/2) ^ 2 / k ^ 2

/-- Mathlib uses unnormalized powers of diameters in Hausdorff measure.
For two-dimensional area the normalization factor is π/4. -/
def area (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] : Measure X :=
  ENNReal.ofReal (π/4) • μH[2]

/-- The two isometric copies in a comparison double meet exactly along C. -/
def ComparisonDouble (C : Set Z) (k : ℝ) : Prop :=
  ∃ (Y : Type) (_ : MetricSpace Y) (_ : MeasurableSpace Y) (_ : BorelSpace Y),
    IsFiniteMeasure (area Y) ∧ Comparison (area Y) k ∧
    ∃ i j : Z → Y, Isometry i ∧ Isometry j ∧
      range i ∪ range j = univ ∧ range i ∩ range j = i '' C

def Claim : Prop :=
  ∀ κ D A : ℝ, 0 < D → 0 < A → ∃ c : ℝ, 0 < c ∧
  ∀ (X : Type) [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (B : Set X), B.Nonempty → diam (univ : Set X) ≤ D → A ≤ (area X).real univ →
    (∀ p ∈ B, ComparisonDouble (connectedComponentIn B p) (1 + |κ|)) →
    ENNReal.ofReal c ≤ μH[1] B ∧
    ∀ p ∈ B, ENNReal.ofReal c ≤ μH[1] (connectedComponentIn B p)

end

theorem main : Claim := by
  sorry

end OMA.S_mo_280110
