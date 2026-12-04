import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The best constant in Poincare-liked inequality in BV and BD space

Source: https://mathoverflow.net/questions/212234
Author: JumpJump

Determine the exact best constant `C` in the `BV`-`BD` Poincare-type inequality
`‖Du‖_{M(Ω)} ≤ C * (‖Du - w‖_{M(Ω)} + ‖u‖_{L^1(Ω)})` over all `u ∈ BV(Ω)` and all `w ∈ ker ℰ(Ω)`
(the distributional kernel of the symmetric gradient `ℰ w = (∇w + ∇w^T) / 2`) on the planar unit
square `Ω = (0, 1) × (0, 1) ⊂ ℝ^2`.
-/

namespace OMA.S_mo_212234

open MeasureTheory Set
open scoped ContDiff

/-- Standard `N`-dimensional Euclidean space `ℝ^N` endowed with the `ℓ^2` norm. -/
abbrev Eucl (N : ℕ) : Type := EuclideanSpace ℝ (Fin N)

/-- The `i`-th standard orthonormal basis vector of `ℝ^N`. -/
noncomputable def stdBasis (N : ℕ) (i : Fin N) : Eucl N :=
  EuclideanSpace.single i (1 : ℝ)

/-- Divergence `∑ i, ∂_i φ_i(x)` of a vector field `φ : ℝ^N → ℝ^N`. -/
noncomputable def divergence (N : ℕ) (φ : Eucl N → Eucl N) (x : Eucl N) : ℝ :=
  ∑ i : Fin N, fderiv ℝ (fun y : Eucl N => φ y i) x (stdBasis N i)

/-- Row-wise divergence `(div Φ)_i(x) = ∑ j, ∂_j Φ_{i,j}(x)` of a matrix field `Φ`. -/
noncomputable def matrixDivergence (N : ℕ) (Φ : Eucl N → Matrix (Fin N) (Fin N) ℝ)
    (x : Eucl N) (i : Fin N) : ℝ :=
  ∑ j : Fin N, fderiv ℝ (fun y : Eucl N => Φ y i j) x (stdBasis N j)

/-- Admissible `C^1_c(Ω; ℝ^N)` test fields with pointwise Euclidean norm at most `1`. -/
def IsAdmissibleTest (N : ℕ) (Ω : Set (Eucl N)) (φ : Eucl N → Eucl N) : Prop :=
  ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω ∧ ∀ x ∈ Ω, ‖φ x‖ ≤ 1

/-- The set of dual pairings `∫_Ω u div φ` over admissible test fields `φ`. -/
def tvGradSet (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) : Set ℝ :=
  {r : ℝ | ∃ φ : Eucl N → Eucl N,
    IsAdmissibleTest N Ω φ ∧ r = ∫ x in Ω, u x * divergence N φ x}

/-- The set of dual pairings `∫_Ω (u div φ + ⟨w, φ⟩)` over admissible test fields `φ`. -/
def tvGradSubSet (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ)
    (w : Eucl N → Eucl N) : Set ℝ :=
  {r : ℝ | ∃ φ : Eucl N → Eucl N,
    IsAdmissibleTest N Ω φ ∧ r = ∫ x in Ω, (u x * divergence N φ x + inner ℝ (w x) (φ x))}

/-- Isotropic total-variation Radon norm `‖Du‖_{M(Ω)}` of the distributional gradient `Du`. -/
noncomputable def tvGrad (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) : ℝ :=
  sSup (tvGradSet N Ω u)

/-- Isotropic total-variation Radon norm `‖Du - w‖_{M(Ω)}` of `Du - w`. -/
noncomputable def tvGradSub (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ)
    (w : Eucl N → Eucl N) : ℝ :=
  sSup (tvGradSubSet N Ω u w)

/-- The `L^1(Ω)` norm `∫_Ω |u(x)| dx`. -/
noncomputable def l1Norm (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) : ℝ :=
  ∫ x in Ω, |u x|

/-- Membership in `BV(Ω)`: `u ∈ L^1(Ω)` and `Du` has finite total variation on `Ω`. -/
def IsBV (N : ℕ) (Ω : Set (Eucl N)) (u : Eucl N → ℝ) : Prop :=
  IntegrableOn u Ω volume ∧ BddAbove (tvGradSet N Ω u)

/-- Membership in `ker ℰ(Ω)`, the distributional kernel of the symmetric gradient
`ℰ w = (∇w + ∇w^T) / 2` on `Ω`. -/
def IsInKerSymGrad (N : ℕ) (Ω : Set (Eucl N)) (w : Eucl N → Eucl N) : Prop :=
  LocallyIntegrableOn w Ω volume ∧
    ∀ Φ : Eucl N → Matrix (Fin N) (Fin N) ℝ,
      (∀ i j : Fin N, ContDiff ℝ ∞ (fun x => Φ x i j)) →
        (∀ i j : Fin N, HasCompactSupport (fun x => Φ x i j)) →
          (∀ i j : Fin N, tsupport (fun x => Φ x i j) ⊆ Ω) →
            (∀ x : Eucl N, (Φ x).transpose = Φ x) →
              ∫ x in Ω, ∑ i : Fin N, w x i * matrixDivergence N Φ x i = 0

/-- The set of valid nonnegative constants `C` in the `BV`-`ker ℰ` Poincare-type inequality
`‖Du‖_{M(Ω)} ≤ C * (‖Du - w‖_{M(Ω)} + ‖u‖_{L^1(Ω)})` on `Ω`. -/
def admissibleConstants (N : ℕ) (Ω : Set (Eucl N)) : Set ℝ :=
  {C : ℝ | 0 ≤ C ∧ ∀ (u : Eucl N → ℝ) (w : Eucl N → Eucl N),
    IsBV N Ω u → IsInKerSymGrad N Ω w →
      tvGrad N Ω u ≤ C * (tvGradSub N Ω u w + l1Norm N Ω u)}

/-- The open planar unit square `(0, 1) × (0, 1) ⊂ ℝ^2`. -/
def unitSquare : Set (Eucl 2) :=
  {x : Eucl 2 | ∀ i : Fin 2, x i ∈ Ioo (0 : ℝ) 1}

/-- The exact best constant in `‖Du‖_{M((0, 1)^2)} ≤ C * (‖Du - w‖_{M((0, 1)^2)} + ‖u‖_{L^1})`
over all `u ∈ BV((0, 1)^2)` and `w ∈ ker ℰ((0, 1)^2)` is `3 * √2`. -/
theorem main : IsLeast (admissibleConstants 2 unitSquare) (3 * Real.sqrt 2) := by
  sorry

end OMA.S_mo_212234
