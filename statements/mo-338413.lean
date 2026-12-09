import Mathlib

/-!
# Effect of the inverse exponential map on the curvature of a given curve

Source: https://mathoverflow.net/questions/338413

For a smooth unit-speed curve `α` on a space of constant sectional curvature (the unit sphere
`S^n ⊂ ℝ^{n+1}` of curvature `+1` or hyperbolic space `H^n ⊂ ℝ^{n+1}` of curvature `-1`, for any
dimension `n ≥ 2`) and a basepoint `x` not equal to `±α(t)`, we study the curve
`γ(s) = exp_x⁻¹(α(s)) ∈ T_x M` viewed in the Euclidean tangent space `T_x M` at `s = t`.

We establish:
1. **Exact `n`-dimensional first- and second-order curvature formula on `S^n` (`κ = +1`)**:
   In terms of the distance `a = d(x, α(t)) ∈ (0, π)`, the radial unit tangent `R` at `α(t)`
   pointing away from `x`, the intrinsic geodesic curvature vector `k_g = α''(t) + α(t)`, the
   angle cosine `c = ⟪α'(t), R⟫`, and the radial curvature component `r_k = ⟪k_g, R⟫`, the
   squared Euclidean speed and squared Euclidean curvature of `γ` at `t` are given by exact
   closed-form expressions involving `λ(a) = a / sin a`, `λ'(a)`, and `μ(a) = (a - sin a cos a) /
   sin² a`.
2. **Exact `n`-dimensional first- and second-order curvature formula on `H^n` (`κ = -1`)**:
   The identical formula holds with `sinh` and `cosh` in place of `sin` and `cos`, using the
   Lorentzian hyperboloid model `H^n = {y ∈ ℝ^{n+1} | ⟪y, y⟫_L = -1, y 0 > 0}`.
3. **2D signed curvature and geodesic specializations**:
   In dimension `n = 2`, the squared curvature formula factors as the square of an explicit signed
   curvature formula `sphereSignedCurv2D` (resp. `hypSignedCurv2D`), and for geodesics (`k_g = 0`)
   it reduces to `sphereGeodCurv` (resp. `hypGeodCurv`).
4. **Sharp qualitative resolution of the perpendicularity conjecture for geodesics**:
   - On `H^n`, for every distance `a > 0`, the curvature of `exp_x⁻¹(α)` for a geodesic is
     strictly maximized at `β = π / 2` (moving perpendicularly to `α'(t)`).
   - On `S^n`, there is a unique critical distance `a_* ∈ (0, π)` (specifically `a_* ≈ 1.2149`)
     such that for `a ∈ (0, a_*]` the curvature is maximized at `β = π / 2`, whereas for every
     `a ∈ (a_*, π)` moving perpendicularly fails to maximize curvature and the global maximum is
     attained at an oblique angle `β_* ∈ (0, π / 2)`.
5. **Universal failure of perpendicularity for non-geodesics at every distance**:
   On both `S^2` and `H^2`, for every distance `a`, there exists an intrinsic curvature `κ_g > 0`
   for which moving perpendicularly (`β = π / 2`) produces zero curvature change, while moving
   radially (`β = 0`) produces strictly nonzero curvature change.
-/

namespace OMA.S_mo_338413

open scoped RealInnerProductSpace

/-- Ambient space `ℝ^{n+1}` for the unit sphere `S^n` and hyperboloid `H^n`. -/
abbrev Vec (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- Minkowski / Lorentzian bilinear form `-u₀ v₀ + ∑_{i=1}^n uᵢ vᵢ` on `ℝ^{n+1}`. -/
def lorentzInner {n : ℕ} (u v : Vec n) : ℝ :=
  -(u 0 * v 0) + ∑ i : Fin n, u i.succ * v i.succ

/-- Inverse hyperbolic cosine `arccosh(u) = log(u + √(u² - 1))` for `u ≥ 1`. -/
noncomputable def arccosh (u : ℝ) : ℝ :=
  Real.log (u + Real.sqrt (u ^ 2 - 1))

/-- Inverse exponential map `exp_x⁻¹(y) ∈ T_x S^n ⊂ ℝ^{n+1}` on the unit sphere `S^n`. -/
noncomputable def sphereInvExp {n : ℕ} (x y : Vec n) : Vec n :=
  (Real.arccos ⟪x, y⟫ / Real.sqrt (1 - ⟪x, y⟫ ^ 2)) • (y - ⟪x, y⟫ • x)

/-- Inverse exponential map `exp_x⁻¹(y) ∈ T_x H^n ⊂ ℝ^{n+1}` on the hyperboloid `H^n`. -/
noncomputable def hypInvExp {n : ℕ} (x y : Vec n) : Vec n :=
  (arccosh (-lorentzInner x y) / Real.sqrt (lorentzInner x y ^ 2 - 1)) •
    (y + lorentzInner x y • x)

/-- Squared Euclidean curvature `(|v|² |w|² - ⟨v, w⟩²) / |v|⁶` of a curve with first derivative
`v` and second derivative `w` with respect to a symmetric bilinear form `ip`. -/
noncomputable def curvatureSq {n : ℕ} (ip : Vec n → Vec n → ℝ) (v w : Vec n) : ℝ :=
  (ip v v * ip w w - (ip v w) ^ 2) / (ip v v) ^ 3

/-- Spherical transverse Gauss-lemma stretch factor `λ(a) = a / sin a`. -/
noncomputable def sphereLam (a : ℝ) : ℝ :=
  a / Real.sin a

/-- Derivative `λ'(a) = (sin a - a cos a) / sin² a` of the spherical stretch factor. -/
noncomputable def sphereLamDeriv (a : ℝ) : ℝ :=
  (Real.sin a - a * Real.cos a) / (Real.sin a) ^ 2

/-- Spherical second-order bending coefficient `μ(a) = (a - sin a cos a) / sin² a`. -/
noncomputable def sphereMu (a : ℝ) : ℝ :=
  (a - Real.sin a * Real.cos a) / (Real.sin a) ^ 2

/-- Hyperbolic transverse Gauss-lemma stretch factor `λ_H(a) = a / sinh a`. -/
noncomputable def hypLam (a : ℝ) : ℝ :=
  a / Real.sinh a

/-- Derivative `λ_H'(a) = (sinh a - a cosh a) / sinh² a` of the hyperbolic stretch factor. -/
noncomputable def hypLamDeriv (a : ℝ) : ℝ :=
  (Real.sinh a - a * Real.cosh a) / (Real.sinh a) ^ 2

/-- Hyperbolic second-order bending coefficient `μ_H(a) = (a - sinh a cosh a) / sinh² a`. -/
noncomputable def hypMu (a : ℝ) : ℝ :=
  (a - Real.sinh a * Real.cosh a) / (Real.sinh a) ^ 2

/-- Unified coordinate-free `n`-dimensional squared curvature formula in constant curvature. -/
noncomputable def curvSqFormula (lam lamp mu c rk kg2 : ℝ) : ℝ :=
  let s2 := 1 - c ^ 2
  let Lam := c ^ 2 + lam ^ 2 * s2
  let Q := 2 * lamp * c ^ 2 + lam * mu * s2
  (lam ^ 2 * Lam * kg2 + lam ^ 2 * (1 - lam ^ 2) * rk ^ 2 - 2 * lam * Q * rk + s2 * Q ^ 2) /
    Lam ^ 3

/-- Euclidean curvature of `exp_x⁻¹(α)` for a geodesic on `S^n` at distance `a` and angle `β`. -/
noncomputable def sphereGeodCurv (a β : ℝ) : ℝ :=
  let lam := sphereLam a
  let Lam := (Real.cos β) ^ 2 + lam ^ 2 * (Real.sin β) ^ 2
  |Real.sin β| * (2 * sphereLamDeriv a * (Real.cos β) ^ 2 + lam * sphereMu a * (Real.sin β) ^ 2) /
    (Lam * Real.sqrt Lam)

/-- Euclidean curvature of `exp_x⁻¹(α)` for a geodesic on `H^n` at distance `a` and angle `β`. -/
noncomputable def hypGeodCurv (a β : ℝ) : ℝ :=
  let lam := hypLam a
  let Lam := (Real.cos β) ^ 2 + lam ^ 2 * (Real.sin β) ^ 2
  |Real.sin β| *
      (-(2 * hypLamDeriv a) * (Real.cos β) ^ 2 + (-(lam * hypMu a)) * (Real.sin β) ^ 2) /
    (Lam * Real.sqrt Lam)

/-- Signed Euclidean curvature of `exp_x⁻¹(α)` for a curve of geodesic curvature `κg` on `S^2`. -/
noncomputable def sphereSignedCurv2D (a β κg : ℝ) : ℝ :=
  let lam := sphereLam a
  let Lam := (Real.cos β) ^ 2 + lam ^ 2 * (Real.sin β) ^ 2
  (lam * κg +
      Real.sin β *
        (2 * sphereLamDeriv a * (Real.cos β) ^ 2 + lam * sphereMu a * (Real.sin β) ^ 2)) /
    (Lam * Real.sqrt Lam)

/-- Signed Euclidean curvature of `exp_x⁻¹(α)` for a curve of geodesic curvature `κg` on `H^2`. -/
noncomputable def hypSignedCurv2D (a β κg : ℝ) : ℝ :=
  let lam := hypLam a
  let Lam := (Real.cos β) ^ 2 + lam ^ 2 * (Real.sin β) ^ 2
  (lam * κg +
      Real.sin β * (2 * hypLamDeriv a * (Real.cos β) ^ 2 + lam * hypMu a * (Real.sin β) ^ 2)) /
    (Lam * Real.sqrt Lam)

theorem main :
    (∀ (n : ℕ) (_ : 2 ≤ n) (x : Vec n) (α : ℝ → Vec n) (t : ℝ),
      ⟪x, x⟫ = 1 →
      ContDiffAt ℝ 2 α t →
      (∀ᶠ s in nhds t, ⟪α s, α s⟫ = 1 ∧ ⟪deriv α s, deriv α s⟫ = 1) →
      -1 < ⟪x, α t⟫ →
      ⟪x, α t⟫ < 1 →
      let γ := fun s => sphereInvExp x (α s)
      let a := Real.arccos ⟪x, α t⟫
      let R := (1 / Real.sin a) • (Real.cos a • α t - x)
      let kg := deriv (deriv α) t + α t
      let c := ⟪deriv α t, R⟫
      let rk := ⟪kg, R⟫
      ⟪deriv γ t, deriv γ t⟫ = c ^ 2 + (sphereLam a) ^ 2 * (1 - c ^ 2) ∧
        curvatureSq (fun u v => ⟪u, v⟫) (deriv γ t) (deriv (deriv γ) t) =
          curvSqFormula (sphereLam a) (sphereLamDeriv a) (sphereMu a) c rk ⟪kg, kg⟫) ∧
    (∀ (n : ℕ) (_ : 2 ≤ n) (x : Vec n) (α : ℝ → Vec n) (t : ℝ),
      lorentzInner x x = -1 →
      0 < x 0 →
      ContDiffAt ℝ 2 α t →
      (∀ᶠ s in nhds t,
        lorentzInner (α s) (α s) = -1 ∧ 0 < (α s) 0 ∧
          lorentzInner (deriv α s) (deriv α s) = 1) →
      1 < -lorentzInner x (α t) →
      let γ := fun s => hypInvExp x (α s)
      let a := arccosh (-lorentzInner x (α t))
      let R := (1 / Real.sinh a) • (Real.cosh a • α t - x)
      let kg := deriv (deriv α) t - α t
      let c := lorentzInner (deriv α t) R
      let rk := lorentzInner kg R
      lorentzInner (deriv γ t) (deriv γ t) = c ^ 2 + (hypLam a) ^ 2 * (1 - c ^ 2) ∧
        curvatureSq lorentzInner (deriv γ t) (deriv (deriv γ) t) =
          curvSqFormula (hypLam a) (hypLamDeriv a) (hypMu a) c rk (lorentzInner kg kg)) ∧
    ((∀ a β κg : ℝ, 0 < a → a < Real.pi →
        (sphereSignedCurv2D a β κg) ^ 2 =
          curvSqFormula (sphereLam a) (sphereLamDeriv a) (sphereMu a)
            (Real.cos β) (-κg * Real.sin β) (κg ^ 2) ∧
        (sphereGeodCurv a β) ^ 2 =
          curvSqFormula (sphereLam a) (sphereLamDeriv a) (sphereMu a) (Real.cos β) 0 0) ∧
      (∀ a β κg : ℝ, 0 < a →
        (hypSignedCurv2D a β κg) ^ 2 =
          curvSqFormula (hypLam a) (hypLamDeriv a) (hypMu a)
            (Real.cos β) (-κg * Real.sin β) (κg ^ 2) ∧
        (hypGeodCurv a β) ^ 2 =
          curvSqFormula (hypLam a) (hypLamDeriv a) (hypMu a) (Real.cos β) 0 0)) ∧
    ((∀ a : ℝ, 0 < a → ∀ β : ℝ,
        hypGeodCurv a β ≤ hypGeodCurv a (Real.pi / 2) ∧
          (|Real.sin β| < 1 → hypGeodCurv a β < hypGeodCurv a (Real.pi / 2))) ∧
      (∃! aStar : ℝ, 0 < aStar ∧ aStar < Real.pi ∧
        (∀ a : ℝ, 0 < a → a ≤ aStar → ∀ β : ℝ,
          sphereGeodCurv a β ≤ sphereGeodCurv a (Real.pi / 2) ∧
            (|Real.sin β| < 1 → sphereGeodCurv a β < sphereGeodCurv a (Real.pi / 2))) ∧
        (∀ a : ℝ, aStar < a → a < Real.pi →
          ∃ βStar : ℝ, 0 < βStar ∧ βStar < Real.pi / 2 ∧
            (∀ β : ℝ, sphereGeodCurv a β ≤ sphereGeodCurv a βStar) ∧
            sphereGeodCurv a (Real.pi / 2) < sphereGeodCurv a βStar))) ∧
    ((∀ a : ℝ, 0 < a → a < Real.pi →
        ∃ κg : ℝ, 0 < κg ∧
          sphereSignedCurv2D a (Real.pi / 2) κg = κg ∧
          0 < |sphereSignedCurv2D a 0 κg - κg|) ∧
      (∀ a : ℝ, 0 < a →
        ∃ κg : ℝ, 0 < κg ∧
          hypSignedCurv2D a (Real.pi / 2) κg = κg ∧
          0 < |hypSignedCurv2D a 0 κg - κg|)) := by
  sorry

end OMA.S_mo_338413
