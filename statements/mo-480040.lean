import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# MathOverflow 480040: Parabolic smoothing for semilinear PDE

Source: https://mathoverflow.net/questions/480040
Author: Student (2024-10-04)

Consider the energy-critical focusing semilinear heat equation on `ℝⁿ` (`n ≥ 3`, in particular
`n = 3` where `4 / (n - 2) = 4` and `2 (n + 2) / (n - 2) = 10`):
  `∂_t u = Δ u + |u|^{4 / (n - 2)} u`,   `u(0, x) = u₀(x) ∈ Ḣ¹(ℝⁿ)`.
For a global (`T = +∞`) classical Duhamel solution `u` (in the sense of Brezis–Cazenave at the
critical Lebesgue exponent `q = 2 n / (n - 2)`), is the spacetime smoothing integral
  `∫_t^{+∞} ∫_{ℝⁿ} |u(s, x)|^{2 (n + 2) / (n - 2)} dx ds`
necessarily finite for every `t > 0`?
-/

namespace OMA.S_mo_480040

/-- The critical Sobolev / Brezis–Cazenave exponent `q = 2 n / (n - 2)` on `ℝⁿ`. -/
noncomputable def critExp (n : ℕ) : ℝ :=
  (2 * (n : ℝ)) / ((n : ℝ) - 2)

/-- The spacetime smoothing exponent `2 p = 2 (n + 2) / (n - 2)` (equal to `10` for `n = 3`). -/
noncomputable def spacetimeExp (n : ℕ) : ℝ :=
  (2 * ((n : ℝ) + 2)) / ((n : ℝ) - 2)

/-- The energy-critical focusing power nonlinearity `|r|^{4 / (n - 2)} r` (equal to `r⁵` for
`n = 3`). -/
noncomputable def critNonlin (n : ℕ) (r : ℝ) : ℝ :=
  |r| ^ ((4 : ℝ) / ((n : ℝ) - 2)) * r

/-- The spatial Laplacian `Δ w(x) = ∑_{i=1}^n ∂_i² w(x)` on `ℝⁿ`. -/
noncomputable def spatialLaplacian {n : ℕ} (w : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, deriv (fun s : ℝ => deriv (fun r : ℝ => w (Function.update x i r)) s) (x i)

/-- The Euclidean heat kernel `G_τ(z) = (4 π τ)^{-n/2} exp(-|z|² / (4 τ))` on `ℝⁿ` for `τ > 0`. -/
noncomputable def heatKernel (n : ℕ) (τ : ℝ) (z : Fin n → ℝ) : ℝ :=
  (4 * Real.pi * τ) ^ (-((n : ℝ) / 2)) * Real.exp (-(∑ i : Fin n, (z i) ^ 2) / (4 * τ))

/-- Membership `u₀ ∈ Ḣ¹(ℝⁿ)` in the homogeneous Sobolev space on `ℝⁿ` (`n ≥ 3`): `u₀` belongs to
the critical Sobolev space `L^{2n/(n-2)}(ℝⁿ)` and admits square-integrable weak partial
derivatives `∂_i u₀ ∈ L²(ℝⁿ)` for all `i`. -/
def MemHomogeneousH1 {n : ℕ} (u₀ : (Fin n → ℝ) → ℝ) : Prop :=
  MeasureTheory.MemLp u₀ (ENNReal.ofReal (critExp n)) MeasureTheory.volume ∧
  ∃ g : Fin n → (Fin n → ℝ) → ℝ,
    (∀ i : Fin n, MeasureTheory.MemLp (g i) 2 MeasureTheory.volume) ∧
    ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        (∫ x : Fin n → ℝ, u₀ x * deriv (fun r : ℝ => φ (Function.update x i r)) (x i)) =
          -(∫ x : Fin n → ℝ, g i x * φ x)

/-- `u : ℝ → (Fin n → ℝ) → ℝ` is a global (`T = +∞`) classical Brezis–Cazenave Duhamel solution of
`∂_t u = Δ u + |u|^{4/(n-2)} u` on `[0, ∞) × ℝⁿ` with initial datum `u₀` at the critical Lebesgue
exponent `q = 2 n / (n - 2)`:
  1. `u(0, x) = u₀(x)` for all `x ∈ ℝⁿ`;
  2. `u` is continuous on `[0, ∞) × ℝⁿ`, `C²` in space and `C¹` in time for `t > 0`, and solves
     `∂_t u(t, x) = Δ u(t, x) + |u(t, x)|^{4/(n-2)} u(t, x)` on `(0, ∞) × ℝⁿ`;
  3. `u ∈ C([0, ∞), L^q(ℝⁿ))`;
  4. `u` satisfies the Duhamel integral equation
       `u(t, x) = (G_t * u₀)(x) + ∫_0^t (G_{t-s} * (|u(s)|^{4/(n-2)} u(s)))(x) ds`
     for all `t > 0` and `x ∈ ℝⁿ`;
  5. `u(t) ∈ L^∞(ℝⁿ)` for every `t > 0` and `lim_{t ↓ 0} t^{n/(2q)} ‖u(t)‖_{L^∞(ℝⁿ)} = 0`. -/
def IsGlobalEnergyCriticalHeatSolution {n : ℕ}
    (u₀ : (Fin n → ℝ) → ℝ) (u : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  let q : ENNReal := ENNReal.ofReal (critExp n)
  (∀ x : Fin n → ℝ, u 0 x = u₀ x) ∧
  ContinuousOn (fun p : ℝ × (Fin n → ℝ) => u p.1 p.2) (Set.Ici 0 ×ˢ Set.univ) ∧
  (∀ t : ℝ, 0 < t → ContDiff ℝ 2 (u t)) ∧
  (∀ t : ℝ, 0 < t → ∀ x : Fin n → ℝ,
    HasDerivAt (fun s : ℝ => u s x) (spatialLaplacian (u t) x + critNonlin n (u t x)) t) ∧
  (∀ t : ℝ, 0 ≤ t → MeasureTheory.MemLp (u t) q MeasureTheory.volume) ∧
  (∀ t₀ : ℝ, 0 ≤ t₀ →
    Filter.Tendsto
      (fun t : ℝ => MeasureTheory.eLpNorm (fun x : Fin n → ℝ => u t x - u t₀ x) q)
      (nhdsWithin t₀ (Set.Ici 0)) (nhds 0)) ∧
  (∀ t : ℝ, 0 < t → ∀ x : Fin n → ℝ,
    MeasureTheory.Integrable (fun y : Fin n → ℝ => heatKernel n t (x - y) * u₀ y) ∧
    (∀ s ∈ Set.Ioo 0 t, MeasureTheory.Integrable
      (fun y : Fin n → ℝ => heatKernel n (t - s) (x - y) * critNonlin n (u s y))) ∧
    IntervalIntegrable
      (fun s : ℝ => ∫ y : Fin n → ℝ, heatKernel n (t - s) (x - y) * critNonlin n (u s y))
      MeasureTheory.volume 0 t ∧
    u t x = (∫ y : Fin n → ℝ, heatKernel n t (x - y) * u₀ y) +
      ∫ s in (0 : ℝ)..t,
        ∫ y : Fin n → ℝ, heatKernel n (t - s) (x - y) * critNonlin n (u s y)) ∧
  (∀ t : ℝ, 0 < t → MeasureTheory.MemLp (u t) ⊤ MeasureTheory.volume) ∧
  Filter.Tendsto
    (fun t : ℝ => t ^ ((n : ℝ) / (2 * critExp n)) *
      (MeasureTheory.eLpNorm (u t) ⊤ MeasureTheory.volume).toReal)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- For the energy-critical focusing semilinear heat equation `∂_t u = Δ u + |u|^4 u` on `ℝ³`
(`n = 3`, `2 (n + 2) / (n - 2) = 10`), does every global (`T = +∞`) classical Brezis–Cazenave
Duhamel solution `u` with initial datum `u₀ ∈ Ḣ¹(ℝ³)` satisfy
  `∫_t^{+∞} ∫_{ℝ³} |u(s, x)|^{10} dx ds < +∞`
for every `t > 0`? -/
theorem main :
    ∀ (u₀ : (Fin 3 → ℝ) → ℝ) (u : ℝ → (Fin 3 → ℝ) → ℝ),
      MemHomogeneousH1 u₀ →
      IsGlobalEnergyCriticalHeatSolution u₀ u →
      ∀ t : ℝ, 0 < t →
        (∫⁻ s : ℝ in Set.Ioi t,
          ∫⁻ x : Fin 3 → ℝ, ‖u s x‖ₑ ^ spacetimeExp 3) < ⊤ := by
  sorry

end OMA.S_mo_480040
