import Mathlib

/-!
# Extension of Sobolev functions on upper half-space

Source: https://mathoverflow.net/questions/197844

Let `D ⊆ ℝ^k` (`k ≥ 1`, `n = k + 1`) be a convex bounded domain, `A : D → (0, ∞)` Lipschitz
continuous, `Ω = {(x', xₙ) ∈ ℝ^n | x' ∈ D, 0 < xₙ < A(x')}` (differing from `0 ≤ xₙ < A(x')`
only by a measure-zero subset of the boundary `{xₙ = 0}` outside `ℝ^n_+`), and `u ∈ C¹(closure Ω)`
vanishing on `closure Ω ∩ {xₙ = 0}`. For `p > 1`, does every `ε > 0` admit an extension
`v ∈ W₀^{1,p}(ℝ^n_+)` agreeing with `u` on `Ω` such that `∫_{ℝ^n_+ \ Ω} ‖∇ v‖^p < ε`?

We formalize the negative answer (`¬ ∀ ...`).
-/

namespace OMA.S_mo_197844

open Filter MeasureTheory
open scoped Topology

/-- `k`-dimensional Euclidean space `ℝ^k`. -/
abbrev E (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- Projection onto the first `k` coordinates of `ℝ^(k + 1)`. -/
noncomputable def projInit {k : ℕ} (x : E (k + 1)) : E k :=
  WithLp.toLp 2 (fun i : Fin k => x i.castSucc)

/-- Open upper half-space `ℝ^(k + 1)_+ = {x | x_{k+1} > 0}`. -/
def upperHalfSpace (k : ℕ) : Set (E (k + 1)) :=
  {x | 0 < x (Fin.last k)}

/-- Domain `Ω = {(x', x_{k+1}) | x' ∈ D, 0 < x_{k+1} < A(x')}`. -/
def domainOmega {k : ℕ} (D : Set (E k)) (A : E k → ℝ) : Set (E (k + 1)) :=
  {x | projInit x ∈ D ∧ 0 < x (Fin.last k) ∧ x (Fin.last k) < A (projInit x)}

/-- Membership in the homogeneous-boundary Sobolev space `W₀^{1,p}(ℝ^(k + 1)_+)`, defined as the
closure of `C_c^∞(ℝ^(k + 1)_+)` in `W^{1,p}(ℝ^(k + 1)_+)`. -/
def IsInW01p (k : ℕ) (p : ℝ) (v : E (k + 1) → ℝ)
    (G : E (k + 1) → (E (k + 1) →L[ℝ] ℝ)) : Prop :=
  AEStronglyMeasurable v (volume.restrict (upperHalfSpace k)) ∧
  AEStronglyMeasurable G (volume.restrict (upperHalfSpace k)) ∧
  IntegrableOn (fun x => |v x| ^ p) (upperHalfSpace k) ∧
  IntegrableOn (fun x => ‖G x‖ ^ p) (upperHalfSpace k) ∧
  ∃ φ : ℕ → E (k + 1) → ℝ,
    (∀ m, ContDiff ℝ ⊤ (φ m) ∧ HasCompactSupport (φ m) ∧
      tsupport (φ m) ⊆ upperHalfSpace k) ∧
    Tendsto (fun m => ∫ x in upperHalfSpace k, |φ m x - v x| ^ p) atTop (𝓝 0) ∧
    Tendsto (fun m => ∫ x in upperHalfSpace k, ‖fderiv ℝ (φ m) x - G x‖ ^ p) atTop (𝓝 0)

/-- Negative answer to MathOverflow 197844: small-exterior-gradient extensions in
`W₀^{1,p}(ℝ^n_+)` do not exist in general. -/
theorem main :
    ¬ (∀ (k : ℕ), 1 ≤ k →
      ∀ (D : Set (E k)) (A : E k → ℝ) (u : E (k + 1) → ℝ) (p ε : ℝ),
        D.Nonempty → IsOpen D → Convex ℝ D → IsConnected D → Bornology.IsBounded D →
        (∀ y ∈ D, 0 < A y) → (∃ K : NNReal, LipschitzOnWith K A D) →
        ContDiffOn ℝ 1 u (closure (domainOmega D A)) →
        (∀ x ∈ closure (domainOmega D A), x (Fin.last k) = 0 → u x = 0) →
        1 < p → 0 < ε →
        ∃ (v : E (k + 1) → ℝ) (G : E (k + 1) → (E (k + 1) →L[ℝ] ℝ)),
          IsInW01p k p v G ∧
          (∀ᵐ x ∂(volume.restrict (domainOmega D A)), v x = u x) ∧
          (∫ x in upperHalfSpace k \ domainOmega D A, ‖G x‖ ^ p) < ε) := by
  sorry

end OMA.S_mo_197844
