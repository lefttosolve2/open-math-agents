import Mathlib

/-!
# Inballs of simplices in a hyperplane arrangement
Source: https://mathoverflow.net/questions/60518/balls-in-arrangements-of-hyperplanes
Credit: @Sylv1an97

This is Theorem 1 of Aronov, Naiman, Pach and Sharir (1993),
https://doi.org/10.1007/BF02573987. A unit normal and an offset describe
each affine hyperplane. The planes defining the inball are tangent to
it, so they do not meet its open interior. The paper's sphere condition
makes the indexing by sets of defining planes unambiguous.
-/

namespace OMA.S_mo_60518

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

def onPlane {d : ℕ} (u x : Point d) (b : ℝ) : Prop :=
  inner ℝ u x = b

noncomputable def planeDistance {d : ℕ} (u x : Point d) (b : ℝ) : ℝ :=
  |inner ℝ u x - b|

def generalPosition {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ) : Prop :=
  (∀ T : Finset (Fin n), T.card = d →
    ∃! x : Point d, ∀ i ∈ T, onPlane (u i) x (b i)) ∧
  (∀ T : Finset (Fin n), T.card = d + 1 →
    ¬ ∃ x : Point d, ∀ i ∈ T, onPlane (u i) x (b i)) ∧
  (∀ (x : Point d) (r : ℝ), 0 < r →
    ({i : Fin n | planeDistance (u i) x (b i) = r} : Set (Fin n)).ncard ≤ d + 1)

def isInball {d n : ℕ} (u : Fin n → Point d) (b : Fin n → ℝ)
    (T : Finset (Fin n)) (x : Point d) (r : ℝ) : Prop :=
  0 < r ∧ (∀ i ∈ T, planeDistance (u i) x (b i) = r) ∧
  ∃ vertices : T → Point d,
    (∀ i : T, ∀ j ∈ T, j ≠ (i : Fin n) → onPlane (u j) (vertices i) (b j)) ∧
    Metric.ball x r ⊆ convexHull ℝ (Set.range vertices)

/-- The number of inballs whose open interior meets exactly `k` planes. -/
theorem main : ∀ (d n : ℕ), 0 < d → d + 1 ≤ n →
    ∀ (u : Fin n → Point d) (b : Fin n → ℝ),
    (∀ i, ‖u i‖ = 1) → generalPosition u b → ∀ k ≤ n - d - 1,
    ({T : Finset (Fin n) | T.card = d + 1 ∧
      ∃ (x : Point d) (r : ℝ), isInball u b T x r ∧
        ({i : Fin n | planeDistance (u i) x (b i) < r} : Set (Fin n)).ncard = k} :
          Set (Finset (Fin n))).ncard = (n - k - 1).choose d := by
  sorry

end OMA.S_mo_60518
