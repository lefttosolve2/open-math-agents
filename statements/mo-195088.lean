import Mathlib

/-!
# Density of restrictions of p-harmonic functions on a hypersurface

Source: https://mathoverflow.net/questions/195088 (Joonas Ilmavirta, 2015-01-28; CC BY-SA).

Let `ω, Ω ⊂ ℝ^n` (`n ≥ 2`) be bounded smooth domains with `closure ω ⊆ Ω`, and let
`1 < p < ∞`. Consider the Sobolev boundary space `B = W^{1,p}(ω) / W^{1,p}_0(ω)` and the
subset `A` consisting of classes in `B` obtained by restricting weakly `p`-harmonic functions
`u ∈ W^{1,p}(Ω)` (weak solutions of `div (|∇u|^{p-2} ∇u) = 0` on `Ω`) to `ω` and projecting
modulo `W^{1,p}_0(ω)`. The question asks whether `A` is dense in `B`.

Conventions: Ambient space is `EuclideanSpace ℝ (Fin n)`. A bounded smooth domain is a
nonempty, bounded, connected open set whose frontier is locally the regular zero set of a
`C^∞` defining function with `ρ < 0` on the domain. Sobolev functions in `W^{1,p}(U)` are
represented by pairs `(u, g)` with `g` a distributional gradient of `u` on `U` and both `u`
and `g` in `L^p(U)`, equipped with the standard norm `(‖u‖_{L^p(U)}^p + ‖g‖_{L^p(U)}^p)^{1/p}`,
and `W^{1,p}_0(U)` is the closure of `C_c^∞(U)` in `W^{1,p}(U)`. Density in the quotient
`W^{1,p}(ω) / W^{1,p}_0(ω)` is stated directly via the induced quotient norm.
-/

namespace OMA.S_mo_195088

open MeasureTheory
open scoped ContDiff

/-- A bounded smooth domain in `ℝ^n`: a nonempty, bounded, connected open set whose
frontier is locally the regular zero level set of a `C^∞` defining function. -/
def IsBoundedSmoothDomain {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsOpen U ∧ U.Nonempty ∧ IsConnected U ∧ Bornology.IsBounded U ∧
    ∀ x ∈ frontier U,
      ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (ρ : EuclideanSpace ℝ (Fin n) → ℝ),
        IsOpen V ∧ x ∈ V ∧ ContDiff ℝ ∞ ρ ∧
        U ∩ V = {y ∈ V | ρ y < 0} ∧
        frontier U ∩ V = {y ∈ V | ρ y = 0} ∧
        ∀ y ∈ frontier U ∩ V, fderiv ℝ ρ y ≠ 0

/-- Smooth compactly supported test functions `φ ∈ C_c^∞(U)`. -/
def IsTestFunction {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- The Euclidean gradient vector `∇φ(x)` of a scalar function `φ` on `ℝ^n`. -/
noncomputable def euclidGrad {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i => fderiv ℝ φ x (EuclideanSpace.single i (1 : ℝ))

/-- `g` is a distributional gradient of `u` on `U`: `u` and `g` are locally integrable on `U`
and `∫_U u ∂_i φ = - ∫_U g_i φ` for every `φ ∈ C_c^∞(U)` and coordinate `i : Fin n`. -/
def HasWeakGrad {n : ℕ} (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  LocallyIntegrableOn u U volume ∧
    LocallyIntegrableOn g U volume ∧
    ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsTestFunction U φ →
      ∀ i : Fin n,
        ∫ x in U, u x * (euclidGrad φ x).ofLp i = -∫ x in U, (g x).ofLp i * φ x

/-- Membership of `(u, g)` in `W^{1,p}(U)`: `g` is a distributional gradient of `u` on `U`
and both `u` and `g` belong to `L^p(U)`. -/
def MemSobolevW1p {n : ℕ} (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  HasWeakGrad U u g ∧
    MemLp u (ENNReal.ofReal p) (volume.restrict U) ∧
    MemLp g (ENNReal.ofReal p) (volume.restrict U)

/-- The `W^{1,p}(U)` norm `(‖u‖_{L^p(U)}^p + ‖g‖_{L^p(U)}^p)^{1/p}` valued in `ℝ≥0∞`. -/
noncomputable def sobolevW1pNorm {n : ℕ} (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ENNReal :=
  (eLpNorm u (ENNReal.ofReal p) (volume.restrict U) ^ p +
    eLpNorm g (ENNReal.ofReal p) (volume.restrict U) ^ p) ^ (1 / p)

/-- Membership of `(w, gw)` in `W^{1,p}_0(U)`, the closure of `C_c^∞(U)` in `W^{1,p}(U)`. -/
def MemSobolevW1pZero {n : ℕ} (p : ℝ) (U : Set (EuclideanSpace ℝ (Fin n)))
    (w : EuclideanSpace ℝ (Fin n) → ℝ)
    (gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  MemSobolevW1p p U w gw ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsTestFunction U φ ∧
        sobolevW1pNorm p U (w - φ) (gw - euclidGrad φ) < ENNReal.ofReal ε

/-- Weak `p`-harmonicity on `Ω`: `∫_Ω ‖∇u‖^{p-2} ⟨∇u, ∇φ⟩ = 0` for all `φ ∈ C_c^∞(Ω)`. -/
def IsWeaklyPHarmonic {n : ℕ} (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (gu : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ φ : EuclideanSpace ℝ (Fin n) → ℝ, IsTestFunction Ω φ →
    ∫ x in Ω, ‖gu x‖ ^ (p - 2) * inner ℝ (gu x) (euclidGrad φ x) = 0

/-- Density in `B = W^{1,p}(ω) / W^{1,p}_0(ω)` of the image `A` of weakly `p`-harmonic
functions in `W^{1,p}(Ω)` under restriction to `ω` and quotient projection modulo
`W^{1,p}_0(ω)`. -/
def HasDensePHarmonicTraces {n : ℕ} (p : ℝ)
    (D Ω : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (gf : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
    MemSobolevW1p p D f gf →
    ∀ ε : ℝ, 0 < ε →
      ∃ (u : EuclideanSpace ℝ (Fin n) → ℝ)
        (gu : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
        MemSobolevW1p p Ω u gu ∧ IsWeaklyPHarmonic p Ω gu ∧
        ∃ (w : EuclideanSpace ℝ (Fin n) → ℝ)
          (gw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
          MemSobolevW1pZero p D w gw ∧
            sobolevW1pNorm p D (u - f - w) (gu - gf - gw) < ENNReal.ofReal ε

theorem main :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (p : ℝ), 1 < p →
        ∀ (D Ω : Set (EuclideanSpace ℝ (Fin n))),
          IsBoundedSmoothDomain D →
          IsBoundedSmoothDomain Ω →
          closure D ⊆ Ω →
          HasDensePHarmonicTraces p D Ω := by
  sorry

end OMA.S_mo_195088
