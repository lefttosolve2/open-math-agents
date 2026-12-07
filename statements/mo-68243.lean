import Mathlib

namespace OMA.S_mo_68243

open MeasureTheory

/-- First-order coordinate partial derivative `∂f/∂x_k` on `ℝ^n`. -/
noncomputable def partialDeriv {n : ℕ} (k : Fin n) (f : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single k 1)

/-- Stereographic transition map `τ(x) = |x|⁻² x` on `ℝ^n \ {0}` between the north-pole and
south-pole stereographic charts of the unit `n`-sphere `S^n`. -/
noncomputable def sphereInversion {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (∑ m : Fin n, x m ^ 2)⁻¹ • x

/-- Jacobian matrix `J_{i, j}(x) = ∂(τ(x)_i)/∂x_j` of the stereographic transition map `τ`. -/
noncomputable def inversionJacobian {n : ℕ} (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => partialDeriv j (fun w => sphereInversion w i) x

/-- A smooth Riemannian metric `g` on the standard `n`-sphere `S^n`, given by its smooth
positive-definite symmetric coordinate matrix fields in the north-pole and south-pole
stereographic charts `S^n \ {N} ≃ ℝ^n` and `S^n \ {S} ≃ ℝ^n`, compatible under the transition
map `sphereInversion` on `ℝ^n \ {0}`. -/
structure SmoothMetricOnSphere (n : ℕ) where
  north : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  south : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  smooth_north : ∀ i j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x => north x i j)
  smooth_south : ∀ i j : Fin n, ContDiff ℝ (⊤ : ℕ∞) (fun x => south x i j)
  posDef_north : ∀ x : Fin n → ℝ, (north x).PosDef
  posDef_south : ∀ x : Fin n → ℝ, (south x).PosDef
  compat :
    ∀ x : Fin n → ℝ, x ≠ 0 →
      let J := inversionJacobian x
      north x = J.transpose * south (sphereInversion x) * J

/-- Christoffel symbols `Γ^k_{i j} = (1/2) ∑_m g^{k m} (∂_i g_{j m} + ∂_j g_{i m} - ∂_m g_{i j})`
of the Levi-Civita connection of a Riemannian metric `g` in local coordinates on `ℝ^n`. -/
noncomputable def christoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (2 : ℝ)⁻¹ *
    ∑ m : Fin n,
      (g x)⁻¹ k m *
        (partialDeriv i (fun w => g w j m) x +
          partialDeriv j (fun w => g w i m) x -
          partialDeriv m (fun w => g w i j) x)

/-- Ricci curvature tensor components
`Ric_{i j} = ∑_k (∂_k Γ^k_{i j} - ∂_j Γ^k_{i k} + ∑_l (Γ^k_{k l} Γ^l_{i j} - Γ^k_{j l} Γ^l_{i k}))`
of a Riemannian metric `g` in local coordinates on `ℝ^n`. -/
noncomputable def ricciTensor {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ k : Fin n,
    (partialDeriv k (fun w => christoffel g w k i j) x -
      partialDeriv j (fun w => christoffel g w k i k) x +
      ∑ l : Fin n,
        (christoffel g x k k l * christoffel g x l i j -
          christoffel g x k j l * christoffel g x l i k))

/-- Scalar curvature `R_g = ∑_{i, j} g^{i j} Ric_{i j}`. -/
noncomputable def scalarCurvature {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, (g x)⁻¹ i j * ricciTensor g x i j

/-- Squared Riemannian norm `|Ric_g|² = ∑_{i, j, p, q} g^{i p} g^{j q} Ric_{i j} Ric_{p q}` of the
Ricci curvature tensor. -/
noncomputable def ricciNormSq {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
    (g x)⁻¹ i p * (g x)⁻¹ j q * ricciTensor g x i j * ricciTensor g x p q

/-- Pointwise Paneitz density
`((n - 4)(n³ - 4n² + 16n - 16) / (16(n - 1)²(n - 2)²)) R_g² - (2(n - 4) / (n - 2)²) |Ric_g|²`. -/
noncomputable def paneitzDensity (n : ℕ) (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) : ℝ :=
  let rn : ℝ := (n : ℝ)
  ((rn - 4) * (rn ^ 3 - 4 * rn ^ 2 + 16 * rn - 16) /
      (16 * (rn - 1) ^ 2 * (rn - 2) ^ 2)) *
      scalarCurvature g x ^ 2 -
    (2 * (rn - 4) / (rn - 2) ^ 2) * ricciNormSq g x

/-- The Paneitz functional `Π(g) = ∫_{S^n} paneitzDensity n g dv_g` of a smooth Riemannian metric
`g` on `S^n`, integrated with respect to `dv_g = √(det g) dx` over the full-measure stereographic
chart `S^n \ {N} ≃ ℝ^n`. -/
noncomputable def paneitzFunctional (n : ℕ) (g : SmoothMetricOnSphere n) : ℝ :=
  ∫ x : Fin n → ℝ, paneitzDensity n g.north x * Real.sqrt (g.north x).det ∂volume

/-- MathOverflow 68243: For every `n > 4`, the Paneitz functional `Π` takes negative values on the
space of smooth Riemannian metrics on `S^n`. -/
theorem main :
    ∀ n : ℕ, 4 < n → ∃ g : SmoothMetricOnSphere n, paneitzFunctional n g < 0 := by
  sorry

end OMA.S_mo_68243
