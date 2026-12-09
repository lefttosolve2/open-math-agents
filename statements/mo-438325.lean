import Mathlib

/-!
# Regularity Theorem for Tempered Distributions and the 4D Light-Cone Distribution

Source: https://mathoverflow.net/questions/438325

We formalize the three parts of the MathOverflow question:

1. **General regularity theorem**: every tempered distribution `T : 𝓢'(Fin d → ℝ, ℂ)` on `ℝ^d`
   is a mixed weak partial derivative `∂^α g` of a continuous, polynomially bounded function
   `g : (Fin d → ℝ) → ℂ` (proved constructively by evaluating `T` against mollified compactly
   supported cutoff-ramp kernels).
2. **Explicit centered-ramp procedure for tempered measures**: for any positive measure `μ` on
   `ℝ^d` of polynomial box growth defining a tempered distribution `T φ = ∫ φ dμ`, the explicit
   continuous polynomially bounded function `measureAntideriv μ` satisfies
   `∂_1^2 ⋯ ∂_d^2 (measureAntideriv μ) = T` in the weak sense; for `μ = δ_0` on `ℝ`, this
   recovers `x ↦ max (x 0) 0`.
3. **The 4D positive light-cone distribution**
   `T(φ) = ∫_{ℝ³} φ(√(y₁² + y₂² + y₃²), y₁, y₂, y₃) / √(y₁² + y₂² + y₃²) dy`:
   it exists and is unique as a tempered distribution on `ℝ^4`, equals the mixed weak partial
   derivative `∂_{x₀}^2 ∂_{x₁} ∂_{x₂} ∂_{x₃} lightConeAntideriv`, and is also represented by the
   explicit continuous polynomially bounded wave potential
   `lightConeWavePot(t, x) = (1/2) max (t - ‖x‖₂) 0` via the weak PDE `∂_t □ lightConeWavePot = T`.
-/

namespace OMA.S_mo_438325

noncomputable section

open MeasureTheory SchwartzMap LineDeriv

/-- The `j`-th standard basis vector in `ℝ^d`. -/
def stdBasis {d : ℕ} (j : Fin d) : Fin d → ℝ := Pi.single j (1 : ℝ)

/-- Auxiliary iterated partial derivative along the first `k` coordinates of `ℝ^d`. -/
def partialDerivAux {d : ℕ} (α : Fin d → ℕ) :
    (k : ℕ) → k ≤ d → 𝓢(Fin d → ℝ, ℂ) → 𝓢(Fin d → ℝ, ℂ)
  | 0, _, φ => φ
  | k + 1, hk, φ =>
      let j : Fin d := ⟨k, hk⟩
      (LineDeriv.lineDerivOp (stdBasis j))^[α j]
        (partialDerivAux α k (Nat.le_of_succ_le hk) φ)

/-- The mixed partial derivative operator `∂^α` on Schwartz space `𝓢(Fin d → ℝ, ℂ)`. -/
def partialDerivOp {d : ℕ} (α : Fin d → ℕ) (φ : 𝓢(Fin d → ℝ, ℂ)) : 𝓢(Fin d → ℝ, ℂ) :=
  partialDerivAux α d (le_refl d) φ

/-- Polynomial growth bound for a function `g : (Fin d → ℝ) → ℂ`. -/
def IsPolyBounded {d : ℕ} (g : (Fin d → ℝ) → ℂ) : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ x : Fin d → ℝ, ‖g x‖ ≤ C * (1 + ‖x‖) ^ N

/-- `T` is the weak mixed partial derivative `∂^α g` of a continuous, polynomially bounded
function `g`. -/
def IsWeakPartialDeriv {d : ℕ} (α : Fin d → ℕ) (g : (Fin d → ℝ) → ℂ)
    (T : 𝓢'(Fin d → ℝ, ℂ)) : Prop :=
  Continuous g ∧ IsPolyBounded g ∧
    ∀ φ : 𝓢(Fin d → ℝ, ℂ),
      T φ = (-1 : ℂ) ^ (∑ j : Fin d, α j) * ∫ x : Fin d → ℝ, g x * partialDerivOp α φ x

/-- The 1D centered ramp kernel `max(x - y, 0)` for `y ≥ 0` and `max(y - x, 0)` for `y < 0`,
vanishing whenever `|x| ≤ |y|` and satisfying `∂_x^2 centeredRamp(x, y) = δ_y(x)`. -/
def centeredRamp (x y : ℝ) : ℝ :=
  if 0 ≤ y then max (x - y) 0 else max (y - x) 0

/-- Polynomial growth of a measure `μ` on centered cubes `[-R, R]^d`. -/
def HasPolyBoxGrowth {d : ℕ} (μ : Measure (Fin d → ℝ)) : Prop :=
  ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧
    ∀ R : ℝ, 0 ≤ R →
      μ (Set.pi Set.univ fun _ : Fin d => Set.Icc (-R) R) ≤ ENNReal.ofReal (C * (1 + R) ^ M)

/-- Explicit continuous antiderivative of a measure `μ` of polynomial box growth obtained by
integrating the tensor product of 1D centered ramps against `μ`. -/
def measureAntideriv {d : ℕ} (μ : Measure (Fin d → ℝ)) (x : Fin d → ℝ) : ℂ :=
  ((∫ y : Fin d → ℝ, (∏ j : Fin d, centeredRamp (x j) (y j)) ∂μ : ℝ) : ℂ)

/-- Euclidean spatial radius `√(y₀² + y₁² + y₂²)` on `ℝ³`. -/
def spatialRadius (y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((y 0) ^ 2 + (y 1) ^ 2 + (y 2) ^ 2)

/-- Characterization of the 4D positive light-cone tempered distribution
`δ(x₀ - √(x₁² + x₂² + x₃²)) / √(x₁² + x₂² + x₃²)`. -/
def IsLightConeDist (T : 𝓢'(Fin 4 → ℝ, ℂ)) : Prop :=
  ∀ φ : 𝓢(Fin 4 → ℝ, ℂ),
    T φ = ∫ y : Fin 3 → ℝ, φ ![spatialRadius y, y 0, y 1, y 2] / (spatialRadius y : ℂ)

/-- Explicit continuous, polynomially bounded function on `ℝ⁴` whose weak partial derivative
`∂_{x₀}^2 ∂_{x₁} ∂_{x₂} ∂_{x₃}` is the 4D positive light-cone distribution. -/
def lightConeAntideriv (x : Fin 4 → ℝ) : ℂ :=
  ((∫ u in (0 : ℝ)..x 1, ∫ v in (0 : ℝ)..x 2, ∫ w in (0 : ℝ)..x 3,
      max (x 0 - Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2)) 0 /
        Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2) : ℝ) : ℂ)

/-- Explicit continuous, polynomially bounded wave potential
`(1/2) max(x₀ - √(x₁² + x₂² + x₃²), 0)` on `ℝ⁴` satisfying `∂_{x₀} □ lightConeWavePot = T`. -/
def lightConeWavePot (x : Fin 4 → ℝ) : ℂ :=
  (((1 / 2 : ℝ) *
    max (x 0 - Real.sqrt ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) 0 : ℝ) : ℂ)

/-- Main theorem combining the general regularity theorem for tempered distributions on `ℝ^d`,
the explicit centered-ramp procedure for tempered measures (recovering `max(x, 0)` for `δ_0`),
and both explicit continuous representations of the 4D positive light-cone distribution. -/
theorem main :
    (∀ (d : ℕ) (T : 𝓢'(Fin d → ℝ, ℂ)),
      ∃ (α : Fin d → ℕ) (g : (Fin d → ℝ) → ℂ), IsWeakPartialDeriv α g T) ∧
    (∀ (d : ℕ) (μ : Measure (Fin d → ℝ)) (T : 𝓢'(Fin d → ℝ, ℂ)),
      HasPolyBoxGrowth μ →
      (∀ φ : 𝓢(Fin d → ℝ, ℂ), T φ = ∫ y : Fin d → ℝ, φ y ∂μ) →
      IsWeakPartialDeriv (fun _ : Fin d => 2) (measureAntideriv μ) T) ∧
    (∀ x : Fin 1 → ℝ,
      measureAntideriv (Measure.dirac (0 : Fin 1 → ℝ)) x = ((max (x 0) 0 : ℝ) : ℂ)) ∧
    (∃! T : 𝓢'(Fin 4 → ℝ, ℂ), IsLightConeDist T) ∧
    (∀ T : 𝓢'(Fin 4 → ℝ, ℂ), IsLightConeDist T →
      IsWeakPartialDeriv ![2, 1, 1, 1] lightConeAntideriv T ∧
      Continuous lightConeWavePot ∧
      IsPolyBounded lightConeWavePot ∧
      ∀ φ : 𝓢(Fin 4 → ℝ, ℂ),
        T φ = -(∫ x : Fin 4 → ℝ,
          lightConeWavePot x *
            (partialDerivOp ![3, 0, 0, 0] φ x -
             partialDerivOp ![1, 2, 0, 0] φ x -
             partialDerivOp ![1, 0, 2, 0] φ x -
             partialDerivOp ![1, 0, 0, 2] φ x))) := by
  sorry

end

end OMA.S_mo_438325
