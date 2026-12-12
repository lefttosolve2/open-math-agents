import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Comparing three measures of noncompactness for critical Sobolev embeddings
Source: https://mathoverflow.net/questions/255793

The question asks for estimates of the reduction coefficients. The answer
below works for any continuous linear map T of real normed spaces, hence
also for the continuous critical inclusion in the question with E = W¹ᵖ(Ω)
and F = L^(np/(n-p))(Ω). It gives an exact single-set test for the Hausdorff
coefficient and two-sided estimates within a factor two of this test for
both other coefficients. No smoothness beyond continuity of the embedding
enters the comparison.

There are typographical issues in the displayed definitions: admissible
cover radii are upward closed, so their suprema are unbounded even for the
unit ball, as checked below. For α and γ one needs infima, and the separated
sequence for β must take values in the set under study.

We work in terms of strict upper tests, avoiding choices at an infimum.
α tests finite covers of diameter at most r, β rules out sequences with
all distances greater than r, and γ tests finite nets of radius r.
Intersecting a cover with the set permits external cover members.
Closed balls and open balls give the same thresholds when every larger
radius is tested. For each test, Rate k says exactly that the image
measure of noncompactness is at most k times the source one: take all
positive admissible r, then all t > k r. Each such source set is bounded.
-/

open Set Metric

namespace OMA.S_mo_255793

variable {X : Type} [MetricSpace X]

def alpha (S : Set X) (r : ℝ) : Prop :=
  ∃ D : Set (Set X), D.Finite ∧ S ⊆ ⋃₀ D ∧
    ∀ A ∈ D, ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ r

def beta (S : Set X) (r : ℝ) : Prop :=
  ∀ f : ℕ → X, (∀ i, f i ∈ S) → ∃ i j, i ≠ j ∧ dist (f i) (f j) ≤ r

def gamma (S : Set X) (r : ℝ) : Prop :=
  ∃ C : Set X, C.Finite ∧ ∀ x ∈ S, ∃ c ∈ C, dist x c ≤ r

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def Rate (P : Set E → ℝ → Prop) (Q : Set F → ℝ → Prop)
    (T : E →L[ℝ] F) (k : ℝ) : Prop :=
  ∀ S r, 0 < r → P S r → ∀ t, k*r < t → Q (T '' S) t

def UnitTest (T : E →L[ℝ] F) (k : ℝ) : Prop :=
  ∀ t, k < t → gamma (T '' closedBall 0 1) t

theorem main : ∀ (T : E →L[ℝ] F) (k : ℝ), 0 ≤ k →
    (∀ R : ℝ, ∃ r > R, alpha (closedBall (0 : E) 1) r ∧ gamma (closedBall (0 : E) 1) r) ∧
    (Rate gamma gamma T k ↔ UnitTest T k) ∧
    (UnitTest T k → Rate alpha alpha T (2*k) ∧ Rate beta beta T (2*k)) ∧
    (Rate alpha alpha T k ∨ Rate beta beta T k → UnitTest T (2*k)) := by
  sorry

end OMA.S_mo_255793
