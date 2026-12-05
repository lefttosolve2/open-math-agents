import Mathlib

/-!
# Real interpolation on a weakly Lipschitz domain

MathOverflow question by Hannes, https://mathoverflow.net/questions/420137

The statement is the displayed real interpolation embedding into the Lipschitz
space. The domain is a bounded connected open set in positive-dimensional
Euclidean space. At each boundary point a local bi-Lipschitz change of ambient
coordinates takes the domain side to the positive coordinate half-space. This
is the weak Lipschitz boundary condition in the question.

The functions are real-valued and are compared on the closure. The Hölder
norm uses a supremum bound and a Hölder seminorm bound. The `C^{1,γ}` norm
uses a supremum bound on the closure and supremum and Hölder bounds for the
Fréchet derivative in the open domain. The function itself is continuous on
the closure, so its values there are the unique continuous extension.

The real interpolation condition with second index infinity is given by the
`K`-functional decomposition inequality at every positive scale. The bound is
uniform in the scale, with a separate decomposition at each scale. Using
decomposition witnesses in place of the infimum is equivalent for finite
interpolation norm, since a fixed enlargement of the bound absorbs arbitrarily
small errors in choosing an infimizing decomposition. The output controls both
the supremum norm and the Lipschitz constant by the same uniform multiple of
the interpolation bound.
-/

namespace OMA.S_mo_420137

open Set
open scoped NNReal

private abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin (d + 1))

private def IsWeakLipschitzDomain {d : ℕ} (Ω : Set (Space d)) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ Bornology.IsBounded Ω ∧
    ∀ x ∈ frontier Ω,
      ∃ (e : OpenPartialHomeomorph (Space d) (Space d)) (L L' : ℝ≥0),
        x ∈ e.source ∧ e x 0 = 0 ∧
        LipschitzOnWith L e e.source ∧ LipschitzOnWith L' e.symm e.target ∧
        ∀ y ∈ e.source, y ∈ Ω ↔ 0 < e y 0

private def HasInterpolationBound {d : ℕ} (Ω : Set (Space d)) (α γ : ℝ≥0)
    (θ : ℝ) (C : ℝ≥0) (f : Space d → ℝ) : Prop :=
  ∀ t : ℝ, 0 < t →
    ∃ (u v : Space d → ℝ) (Dv : Space d → Space d →L[ℝ] ℝ)
      (su hu sv sd hd : ℝ≥0),
      EqOn f (u + v) (closure Ω) ∧
      (∀ x ∈ closure Ω, ‖u x‖ ≤ (su : ℝ)) ∧ HolderOnWith hu α u (closure Ω) ∧
      ContinuousOn v (closure Ω) ∧ (∀ x ∈ closure Ω, ‖v x‖ ≤ (sv : ℝ)) ∧
      (∀ x ∈ Ω, HasFDerivWithinAt v (Dv x) Ω x ∧ ‖Dv x‖ ≤ (sd : ℝ)) ∧
      HolderOnWith hd γ Dv Ω ∧
      (su : ℝ) + (hu : ℝ) + t * ((sv : ℝ) + (sd : ℝ) + (hd : ℝ)) ≤ (C : ℝ) * t ^ θ

theorem main :
    ∀ (d : ℕ) (Ω : Set (Space d)) (α γ : ℝ≥0),
      IsWeakLipschitzDomain Ω → 0 < γ → γ ≤ α → α < 1 →
      ∃ (θ : ℝ) (A : ℝ≥0), 0 < θ ∧ θ < 1 ∧ 0 < A ∧
        ∀ (f : Space d → ℝ) (C : ℝ≥0),
          HasInterpolationBound Ω α γ θ C f →
            (∀ x ∈ closure Ω, ‖f x‖ ≤ (A * C : ℝ≥0)) ∧
            LipschitzOnWith (A * C) f (closure Ω) := by
  sorry

end OMA.S_mo_420137
