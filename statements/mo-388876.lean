import Mathlib

/-!
# The Dirichlet H² estimate on a three-dimensional annulus

Source: https://mathoverflow.net/questions/388876
Question by Ma Joad; formalization by @momiji555.

This states the estimate requested in the annulus exercise. The source also asks
for a proof using spherical coordinates; a proposition does not prescribe a proof
method. No radiality or classical smoothness of the weak solution is assumed.

An annulus has radii 0 < r₁ < r₂. We use its open interior for Sobolev spaces;
the two boundary spheres in the source's closed-annulus notation have volume zero.
H¹₀ is defined by approximation by smooth compactly supported test functions in
the H¹ norm. Weak derivatives are defined by integration by parts against those
test functions. These local Sobolev definitions are supplied explicitly.

The H² norm sums the squares of all ordered second partial derivatives (the
Hilbert--Schmidt Hessian convention). This is equivalent to the multi-index norm;
the unspecified constant C can absorb that fixed normalization. C depends only
on the annulus, and is uniform in u and f. The body of main is intentionally
unproved: this contribution registers the statement, not a mathematical proof.
-/

namespace OMA.S_mo_388876

open MeasureTheory Filter
open scoped ContDiff

abbrev Space := EuclideanSpace ℝ (Fin 3)

def annulus (r₁ r₂ : ℝ) : Set Space :=
  {x | r₁ < ‖x‖ ∧ ‖x‖ < r₂}

noncomputable def partialDerivative (i : Fin 3) (φ : Space → ℝ) (x : Space) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.basisFun (Fin 3) ℝ i)

def IsTestFunction (U : Set Space) (φ : Space → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

noncomputable def l2Norm (U : Set Space) (v : Space → ℝ) : ℝ :=
  (eLpNorm v 2 (volume.restrict U)).toReal

def HasWeakPartial (U : Set Space) (v w : Space → ℝ) (i : Fin 3) : Prop :=
  ∀ φ : Space → ℝ, IsTestFunction U φ →
    (∫ x in U, v x * partialDerivative i φ x) = -(∫ x in U, w x * φ x)

noncomputable def h1NormSq (U : Set Space) (u : Space → ℝ)
    (g : Fin 3 → Space → ℝ) : ℝ :=
  l2Norm U u ^ 2 + ∑ i, l2Norm U (g i) ^ 2

/-- An L² function with L² weak gradient, in the H¹ closure of C∞_c(U). -/
def InH10 (U : Set Space) (u : Space → ℝ) (g : Fin 3 → Space → ℝ) : Prop :=
  MemLp u 2 (volume.restrict U) ∧
  (∀ i, MemLp (g i) 2 (volume.restrict U) ∧ HasWeakPartial U u (g i) i) ∧
  ∃ φ : ℕ → Space → ℝ,
    (∀ n, IsTestFunction U (φ n)) ∧
    Tendsto (fun n => h1NormSq U (fun x => u x - φ n x)
      (fun i x => g i x - partialDerivative i (φ n) x)) atTop (nhds 0)

/-- The weak form of Δu = f, where g is the weak gradient of u. -/
def IsWeakPoissonSolution (U : Set Space) (g : Fin 3 → Space → ℝ)
    (f : Space → ℝ) : Prop :=
  ∀ φ : Space → ℝ, IsTestFunction U φ →
    (∫ x in U, ∑ i, g i x * partialDerivative i φ x) = -(∫ x in U, f x * φ x)

/-- H i j is the weak derivative ∂ⱼ(∂ᵢu), required to belong to L²(U). -/
def IsL2WeakHessian (U : Set Space) (g : Fin 3 → Space → ℝ)
    (H : Fin 3 → Fin 3 → Space → ℝ) : Prop :=
  ∀ i j, MemLp (H i j) 2 (volume.restrict U) ∧ HasWeakPartial U (g i) (H i j) j

noncomputable def h2Norm (U : Set Space) (u : Space → ℝ)
    (g : Fin 3 → Space → ℝ) (H : Fin 3 → Fin 3 → Space → ℝ) : ℝ :=
  Real.sqrt (h1NormSq U u g + ∑ i, ∑ j, l2Norm U (H i j) ^ 2)

theorem main :
    ∀ r₁ r₂ : ℝ, 0 < r₁ → r₁ < r₂ →
      ∃ C : ℝ, 0 < C ∧
        ∀ (u f : Space → ℝ) (g : Fin 3 → Space → ℝ),
          InH10 (annulus r₁ r₂) u g →
          MemLp f 2 (volume.restrict (annulus r₁ r₂)) →
          IsWeakPoissonSolution (annulus r₁ r₂) g f →
          ∃ H : Fin 3 → Fin 3 → Space → ℝ,
            IsL2WeakHessian (annulus r₁ r₂) g H ∧
            h2Norm (annulus r₁ r₂) u g H ≤ C * l2Norm (annulus r₁ r₂) f := by
  sorry

end OMA.S_mo_388876
