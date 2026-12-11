import Mathlib

/-!
# MathOverflow 178077: Analytic torus compactification of planar polynomial vector fields

Source: https://mathoverflow.net/questions/178077

The Poincaré compactification uses a single real-analytic embedding `φ : ℝ² → S²₊` such that for
every polynomial vector field `X` of degree `n`, `z^(n-1) • φ_* X` extends to a real-analytic
vector field on `S²`. MathOverflow 178077 asks whether there is an analogous embedding `ψ` from
`ℝ² \ {0}` onto `𝕋² \ S¹` carrying polynomial vector fields `X` on `ℝ²` with a unique singularity
at the origin (such as Liénard equations) to real-analytic vector fields `g • ψ_* X` on `𝕋²`, where
`g : 𝕋² → ℝ` is real-analytic and vanishes on `S¹`.

Conventions:
- `Plane` is `ℝ × ℝ` and `Torus` is `AddCircle (1 : ℝ) × AddCircle (1 : ℝ)` with universal
  covering projection `torusProj : Plane → Torus` and essential circle
  `torusCircle = {p : Torus | p.2 = 0}` (whose complement is homeomorphic to `ℝ² \ {0}`).
- A real-analytic function `g : Torus → ℝ` (resp. vector field `Y : Torus → Plane`, in the global
  real-analytic coordinate frame of `ℝ² / ℤ²`) is one whose pullback along `torusProj` is
  real-analytic everywhere on `Plane`.
- `IsCompactification` allows the non-trivial real-analytic multiplier `g` (vanishing on
  `torusCircle`, not identically zero) to depend on `X`, which strengthens any refutation of a
  universal embedding `ψ`.
-/

namespace OMA.S_mo_178077

open scoped Topology

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := ℝ × ℝ

/-- The two-dimensional torus `𝕋² = (ℝ / ℤ) × (ℝ / ℤ)`. -/
abbrev Torus := AddCircle (1 : ℝ) × AddCircle (1 : ℝ)

/-- The universal covering projection `ℝ² → 𝕋²`. -/
def torusProj (z : Plane) : Torus := (z.1, z.2)

/-- The standard essential circle `S¹ × {0} ⊂ 𝕋²`. -/
def torusCircle : Set Torus := {p : Torus | p.2 = 0}

/-- A polynomial vector field on `ℝ²`. -/
def IsPolyVectorField (X : Plane → Plane) : Prop :=
  ∃ P Q : MvPolynomial (Fin 2) ℝ,
    ∀ x : Plane, X x = (MvPolynomial.eval ![x.1, x.2] P, MvPolynomial.eval ![x.1, x.2] Q)

/-- A vector field on `ℝ²` whose unique singularity (zero) is the origin. -/
def HasUniqueZeroAtOrigin (X : Plane → Plane) : Prop :=
  ∀ x : Plane, X x = 0 ↔ x = 0

/-- A differentiable embedding (diffeomorphism) `ψ : ℝ² \ {0} → 𝕋² \ S¹`, expressed via local lifts
to the universal cover `ℝ²` that are differentiable with bijective Fréchet derivative (strictly
weaker than requiring `ψ` to be smooth or real-analytic). -/
def IsTorusEmbedding
    (ψ : {x : Plane // x ≠ 0} ≃ₜ {p : Torus // p ∉ torusCircle}) : Prop :=
  ∀ x : {x : Plane // x ≠ 0}, ∃ φ : Plane → Plane,
    DifferentiableAt ℝ φ x.1 ∧
    (∀ᶠ y in 𝓝 x.1, ∀ hy : y ≠ 0, torusProj (φ y) = (ψ ⟨y, hy⟩).1) ∧
    Function.Bijective (fderiv ℝ φ x.1)

/-- `g • ψ_* X` extends to a real-analytic vector field `Y` on `𝕋²`, where `g : 𝕋² → ℝ` is a
non-trivial real-analytic function vanishing on `S¹`. -/
def IsCompactification
    (ψ : {x : Plane // x ≠ 0} ≃ₜ {p : Torus // p ∉ torusCircle})
    (X : Plane → Plane) (g : Torus → ℝ) (Y : Torus → Plane) : Prop :=
  (∀ z : Plane, AnalyticAt ℝ (fun w => g (torusProj w)) z) ∧
  (∀ p ∈ torusCircle, g p = 0) ∧
  (∃ p : Torus, g p ≠ 0) ∧
  (∀ z : Plane, AnalyticAt ℝ (fun w => Y (torusProj w)) z) ∧
  ∀ (x : {x : Plane // x ≠ 0}) (φ : Plane → Plane),
    (∀ᶠ y in 𝓝 x.1, ∀ hy : y ≠ 0, torusProj (φ y) = (ψ ⟨y, hy⟩).1) →
    DifferentiableAt ℝ φ x.1 →
    g (ψ x).1 • (fderiv ℝ φ x.1 (X x.1)) = Y (ψ x).1

/-- Existence of a torus compactification embedding `ψ : ℝ² \ {0} → 𝕋² \ S¹` carrying every planar
polynomial vector field with a unique singularity at the origin to a real-analytic vector field
`g • ψ_* X` on `𝕋²`. -/
theorem main :
    ∃ ψ : {x : Plane // x ≠ 0} ≃ₜ {p : Torus // p ∉ torusCircle},
      IsTorusEmbedding ψ ∧
      ∀ X : Plane → Plane, IsPolyVectorField X → HasUniqueZeroAtOrigin X →
        ∃ (g : Torus → ℝ) (Y : Torus → Plane),
          IsCompactification ψ X g Y := by
  sorry

end OMA.S_mo_178077
