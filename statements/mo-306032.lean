import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Defs.Basic

/-!
# Determinant as a Hamiltonian

Source: https://mathoverflow.net/questions/306032
Author: Ali Taghavi

Are there two smooth symplectic structures `ω₁, ω₂` on `M_{2n}(ℝ)` (real `2n × 2n` matrices,
of real dimension `4n²` and half-dimension `2n²`) such that the determinant function
`det : M_{2n}(ℝ) → ℝ` is Liouville completely integrable with respect to `ω₁` and is not
Liouville completely integrable with respect to `ω₂`?
-/

namespace OMA.S_mo_306032

open scoped Matrix.Norms.Elementwise

/-- Real `2n × 2n` matrix space `M_{2n}(ℝ)`. -/
abbrev MatrixSpace (n : ℕ) : Type :=
  Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ

/-- Differential `2`-forms on `M_{2n}(ℝ)`, assigning to each matrix `X` a real bilinear form
on the tangent space `M_{2n}(ℝ)`. -/
abbrev TwoForm (n : ℕ) : Type :=
  MatrixSpace n → MatrixSpace n →ₗ[ℝ] MatrixSpace n →ₗ[ℝ] ℝ

/-- A smooth (`C^∞`) symplectic structure on `M_{2n}(ℝ)`: smooth in the basepoint, alternating,
pointwise nondegenerate, and closed (`dω = 0`). -/
def IsSymplecticStructure (n : ℕ) (ω : TwoForm n) : Prop :=
  (∀ U V : MatrixSpace n, ContDiff ℝ (⊤ : ℕ∞) (fun X => ω X U V)) ∧
    (∀ X U : MatrixSpace n, ω X U U = 0) ∧
    (∀ X U : MatrixSpace n, (∀ V : MatrixSpace n, ω X U V = 0) → U = 0) ∧
    (∀ X U V W : MatrixSpace n,
      fderiv ℝ (fun Y => ω Y V W) X U +
        fderiv ℝ (fun Y => ω Y W U) X V +
        fderiv ℝ (fun Y => ω Y U V) X W = 0)

/-- Two functions `f, g : M_{2n}(ℝ) → ℝ` Poisson-commute with respect to `ω` if their
Hamiltonian vectors `X_f, X_g` satisfy `ω(X_f, X_g) = 0` at every point of `M_{2n}(ℝ)`. -/
def PoissonCommute (n : ℕ) (ω : TwoForm n)
    (f g : MatrixSpace n → ℝ) : Prop :=
  ∀ X U V : MatrixSpace n,
    (∀ W : MatrixSpace n, ω X U W = fderiv ℝ f X W) →
    (∀ W : MatrixSpace n, ω X V W = fderiv ℝ g X W) →
    ω X U V = 0

/-- Liouville complete integrability of a Hamiltonian `H : M_{2n}(ℝ) → ℝ` with respect to `ω`:
existence of `2n² = (1/2) dim_ℝ M_{2n}(ℝ)` smooth functions containing `H` that pairwise
Poisson-commute and have linearly independent differentials on a dense subset of `M_{2n}(ℝ)`. -/
def IsCompletelyIntegrable (n : ℕ) (ω : TwoForm n)
    (H : MatrixSpace n → ℝ) : Prop :=
  ∃ f : Fin (2 * n ^ 2) → MatrixSpace n → ℝ,
    (∀ i, ContDiff ℝ (⊤ : ℕ∞) (f i)) ∧
      (∃ i₀, f i₀ = H) ∧
      (∀ i j, PoissonCommute n ω (f i) (f j)) ∧
      Dense {X : MatrixSpace n | LinearIndependent ℝ (fun i => fderiv ℝ (f i) X)}

/-- For every `n ≥ 1`, `M_{2n}(ℝ)` admits two smooth symplectic structures `ω₁, ω₂` such that
`det : M_{2n}(ℝ) → ℝ` is completely integrable with respect to `ω₁` and is not completely
integrable with respect to `ω₂`. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ ω₁ ω₂ : TwoForm n,
        IsSymplecticStructure n ω₁ ∧
          IsSymplecticStructure n ω₂ ∧
          IsCompletelyIntegrable n ω₁ Matrix.det ∧
          ¬ IsCompletelyIntegrable n ω₂ Matrix.det := by
  sorry

end OMA.S_mo_306032
