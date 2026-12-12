import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Meromorphic continuation of cutoff resolvent on homogeneous Sobolev space

Formalization of MathOverflow question 266553: for every dimension `n ≥ 2` and every smooth
compactly supported cutoff `χ ∈ C_0^∞(ℝ^n)`, can the cutoff free Laplacian resolvent
`χ R_0(λ) χ` (with `R_0(λ) = (-Δ - λ^2)^{-1}` on `{Im λ > 0}`) be meromorphically continued
through the real spectrum to all of `ℂ` (for odd `n`) or to the logarithmic cover `Λ ≅ ℂ` of
`ℂ \ {0}` (via `λ = exp z`, for even `n`) as a family of bounded linear operators
`Ḣ^1(ℝ^n) → Ḣ^1(ℝ^n)` with finite-order poles?

Here `Ḣ^1(ℝ^n)` is the Hilbert completion of `C_0^∞(ℝ^n)` under the homogeneous Sobolev norm
`‖φ‖_{Ḣ^1}^2 = ∫_{ℝ^n} |∇φ(x)|^2 dx`, and `R_0(λ)` is defined on `C_0^∞(ℝ^n)` via the unitary
Fourier transform `φ̂(ξ) = ∫ e^{-2πi⟨y,ξ⟩} φ(y) dy`, so that `(-Δ - λ^2) R_0(λ) φ = φ`
corresponds to division by `4π^2 ‖ξ‖^2 - λ^2` in frequency space.
-/

namespace OMA.S_mo_266553

/-- Euclidean space `ℝ^n` equipped with the standard inner product and Lebesgue measure. -/
abbrev Rn (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- Smooth compactly supported complex-valued test functions `C_0^∞(ℝ^n)`. -/
def IsSmoothCompact (n : ℕ) (φ : Rn n → ℂ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ

/-- Squared homogeneous Sobolev `Ḣ^1(ℝ^n)` seminorm `∫ |∇φ(x)|^2 dx`. -/
noncomputable def dotH1NormSq (n : ℕ) (φ : Rn n → ℂ) : ℝ :=
  ∫ x : Rn n, ∑ i : Fin n, ‖fderiv ℝ φ x (EuclideanSpace.single i 1)‖ ^ 2

/-- Standard Fourier transform `φ̂(ξ) = ∫ e^{-2πi⟨y,ξ⟩} φ(y) dy` on `ℝ^n`. -/
noncomputable def fourierHat (n : ℕ) (φ : Rn n → ℂ) (ξ : Rn n) : ℂ :=
  ∫ y : Rn n,
    Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ y ξ : ℂ)) * φ y

/-- Free Laplacian resolvent `R_0(λ) = (-Δ - λ^2)^{-1}` defined via Fourier inversion:
`R_0(λ) φ(x) = ∫ e^{2πi⟨x,ξ⟩} φ̂(ξ) / (4π^2 ‖ξ‖^2 - λ^2) dξ`. -/
noncomputable def freeResolvent (n : ℕ) (lam : ℂ) (φ : Rn n → ℂ) (x : Rn n) : ℂ :=
  ∫ ξ : Rn n,
    Complex.exp ((2 * (Real.pi : ℂ) * Complex.I) * (inner ℝ x ξ : ℂ)) *
      (fourierHat n φ ξ / (((4 * Real.pi ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) - lam ^ 2))

/-- Cutoff free resolvent `u ↦ χ R_0(λ) (χ u)`. -/
noncomputable def cutoffResolvent (n : ℕ) (χ : Rn n → ℂ) (lam : ℂ)
    (u : Rn n → ℂ) (x : Rn n) : ℂ :=
  χ x * freeResolvent n lam (fun y => χ y * u y) x

/-- Covering map from the continuation domain `ℂ`: the identity for odd `n`, and the exponential
map `z ↦ exp z` parametrizing the logarithmic cover `Λ` of `ℂ \ {0}` for even `n`. -/
noncomputable def coverMap (n : ℕ) (z : ℂ) : ℂ :=
  if Odd n then z else Complex.exp z

/-- Lift of the physical upper half-plane `{λ ∈ ℂ | Im λ > 0}` into the continuation domain `ℂ`. -/
def physRegion (n : ℕ) : Set ℂ :=
  if Odd n then {z : ℂ | 0 < z.im} else {z : ℂ | 0 < z.im ∧ z.im < Real.pi}

/-- Specification that `(H, ι)` is the complex Hilbert space completion of `C_0^∞(ℝ^n)` with respect
to the homogeneous Sobolev norm `‖φ‖_{Ḣ^1} = (∫ |∇φ|^2)^{1/2}`. -/
structure IsDotH1Completion (n : ℕ) (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (ι : (Rn n → ℂ) → H) : Prop where
  map_add : ∀ u v, IsSmoothCompact n u → IsSmoothCompact n v →
    ι (fun x => u x + v x) = ι u + ι v
  map_smul : ∀ (c : ℂ) u, IsSmoothCompact n u →
    ι (fun x => c * u x) = c • ι u
  norm_sq_eq : ∀ u, IsSmoothCompact n u → ‖ι u‖ ^ 2 = dotH1NormSq n u
  dense_range : DenseRange (fun u : {f : Rn n → ℂ // IsSmoothCompact n f} => ι u.1)

/-- Existence of a meromorphic continuation of `λ ↦ χ R_0(λ) χ` as a bounded linear operator
`Ḣ^1(ℝ^n) → Ḣ^1(ℝ^n)` from `physRegion n` to all of `ℂ` (via `coverMap n`), with closed discrete
pole set `P` and finite-order poles. -/
def HasDotH1MeromorphicContinuation (n : ℕ) (χ : Rn n → ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (ι : (Rn n → ℂ) → H) (P : Set ℂ) (T : ℂ → (H →L[ℂ] H)),
    IsDotH1Completion n H ι ∧
    (∀ z : ℂ, ∃ r : ℝ, 0 < r ∧ (Metric.ball z r \ {z}) ∩ P = ∅) ∧
    DifferentiableOn ℂ T (Set.univ \ P) ∧
    (∀ p ∈ P, ∃ (m : ℕ) (r M : ℝ), 0 < r ∧ 0 ≤ M ∧
      ∀ z ∈ Metric.ball p r \ {p}, ‖z - p‖ ^ m * ‖T z‖ ≤ M) ∧
    (∀ z ∈ physRegion n \ P, ∀ u, IsSmoothCompact n u →
      T z (ι u) = ι (cutoffResolvent n χ (coverMap n z) u))

/-- Main question of MO 266553: for all `n ≥ 2` and all `χ ∈ C_0^∞(ℝ^n)`, the cutoff free
resolvent `χ R_0(λ) χ` admits a meromorphic continuation as a bounded operator on `Ḣ^1(ℝ^n)`
(to `ℂ` when `n` is odd, and to the logarithmic cover of `ℂ \ {0}` when `n` is even). -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∀ χ : Rn n → ℂ, IsSmoothCompact n χ →
        HasDotH1MeromorphicContinuation n χ := by
  sorry

end OMA.S_mo_266553
