import Mathlib

/-!
# Optimal Decay Exponents for Fractional Burgers Rarefaction Waves

Source: https://arxiv.org/abs/2610.42125
Credit: @mbilenko03

Formalization of the open question posed by Tuoc Phan and Atanas G. Stefanov in
arXiv:2610.42125 (Abstract, Theorem 1.1, eq. (1.5), and Remark 1.2):
whether the logarithmic factor `[1 + log(2 + t)]` in the upper decay estimate (1.5)
toward rarefaction waves for the one-dimensional fractional Burgers equation
`u_t + Λ^α u + u u_x = 0` (`α ∈ (1, 2)`) is necessary.

Following Theorem 1.1 and Remark 1.2, we state the log-free version of the upper bound (1.5)
with the exact same quantifiers, ranges (`α ∈ (1, 2)`, `u_- < u_+`, `p ∈ (q_c, ∞]` where
`q_c = 1 / (α - 1)`), initial-data hypotheses (`u_0 ∈ L^∞(ℝ)` with
`u_0 - w^R(0, ·) ∈ L^p(ℝ) ∩ L^{q_c, ∞}(ℝ)`), linear norm prefactor, and optimal algebraic
decay exponent `(α - 1 - 1 / p) / α`. Proving `main` shows the logarithmic factor is not
necessary; disproving `main` shows the log-free uniform bound (1.5) fails.

The fractional Laplacian `Λ^α = (-∂_x^2)^(α / 2)` with Fourier symbol `|ξ|^α` is encoded via
its exact symmetric-difference integral representation (2.7), which agrees identically with
the distributional Fourier multiplier on `C_b^2(ℝ)` (and in particular on every positive
time slice of the bounded smooth solution in Theorem 2.1), with exact normalization constant
`c_α = Γ(1 + α) sin(π α / 2) / π`. The solution class `IsBoundedSolution` records the
regularity, global `L^∞` bound, classical PDE on `(0, ∞) × ℝ`, and `t ↘ 0` initial trace
(`weak-*` in `L^∞` and strong in `L^r_loc` for all `r ∈ [1, ∞)`) of Theorem 2.1.
-/

open Filter MeasureTheory
open scoped ContDiff Topology

namespace OMA.S_arxiv_2610_42125

/-- The critical scaling exponent `q_c = 1 / (α - 1)` for `α ∈ (1, 2)`. -/
noncomputable def criticalExponent (α : ℝ) : ℝ :=
  (α - 1)⁻¹

/-- The reciprocal `1 / p` for `p ∈ (0, ∞]`, with the convention `1 / ∞ = 0`. -/
noncomputable def invExponent (p : ENNReal) : ℝ :=
  if p = ⊤ then 0 else p.toReal⁻¹

/-- The optimal algebraic decay exponent `(α - 1 - 1 / p) / α` from Theorem 1.1. -/
noncomputable def decayExponent (α : ℝ) (p : ENNReal) : ℝ :=
  (α - 1 - invExponent p) / α

/-- The inviscid Burgers rarefaction wave `w^R(t, x)` connecting constant states `uMinus < uPlus`,
defined by eq. (1.4) at `t = 0` and eq. (1.2) for `t > 0`. -/
noncomputable def rarefactionWave (uMinus uPlus : ℝ) (t x : ℝ) : ℝ :=
  if t ≤ 0 then
    if x < 0 then uMinus else uPlus
  else if x ≤ uMinus * t then
    uMinus
  else if x < uPlus * t then
    x / t
  else
    uPlus

/-- The weak-Lorentz quasi-norm `‖f‖_{L^{q, ∞}(ℝ)} = sup_{λ > 0} λ |{x ∈ ℝ : |f(x)| > λ}|^{1/q}`
from eq. (1.3), taking values in `ENNReal`. -/
noncomputable def weakLorentzNorm (q : ℝ) (f : ℝ → ℝ) : ENNReal :=
  ⨆ (lam : ℝ) (_ : 0 < lam),
    ENNReal.ofReal lam * (volume {x : ℝ | lam < |f x|}) ^ q⁻¹

/-- Exact normalization constant `c_α = Γ(1 + α) sin(π α / 2) / π` for the one-dimensional
fractional Laplacian `Λ^α = (-∂_x^2)^(α / 2)` with Fourier symbol `|ξ|^α` (`α ∈ (1, 2)`). -/
noncomputable def fracLaplacianConst (α : ℝ) : ℝ :=
  Real.Gamma (1 + α) * Real.sin (Real.pi * α / 2) / Real.pi

/-- The one-dimensional fractional Laplacian `Λ^α f(x)` for `α ∈ (1, 2)`, given by the
normalized symmetric-difference integral representation (2.7):
`c_α ∫_0^∞ (2 f(x) - f(x + h) - f(x - h)) / h^(1 + α) dh`. -/
noncomputable def fracLaplacian (α : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  fracLaplacianConst α *
    ∫ h in Set.Ioi (0 : ℝ), (2 * f x - f (x + h) - f (x - h)) / h ^ (1 + α)

/-- The unique global bounded classical solution class for the fractional Burgers Cauchy problem
(1.1) with initial datum `u₀ ∈ L^∞(ℝ)`, as characterized in Theorem 2.1 of arXiv:2610.42125. -/
def IsBoundedSolution (α : ℝ) (u₀ : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  (∀ x : ℝ, u 0 x = u₀ x) ∧
  (∀ t : ℝ, 0 < t → ∀ x : ℝ, ENNReal.ofReal |u t x| ≤ eLpNorm u₀ ⊤ volume) ∧
  ContDiffOn ℝ ∞ (Function.uncurry u) (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) ∧
  (∀ τ T : ℝ, 0 < τ → τ < T → ∀ n : ℕ, ∃ M : ℝ,
    ∀ p ∈ Set.Icc τ T ×ˢ (Set.univ : Set ℝ),
      ‖iteratedFDeriv ℝ n (Function.uncurry u) p‖ ≤ M) ∧
  (∀ t : ℝ, 0 < t → ∀ x : ℝ,
    deriv (fun s => u s x) t + fracLaplacian α (u t) x + u t x * deriv (u t) x = 0) ∧
  (∀ φ : ℝ → ℝ, Integrable φ volume →
    Tendsto (fun t => ∫ x, u t x * φ x) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ x, u₀ x * φ x))) ∧
  (∀ r : ℝ, 1 ≤ r → ∀ a b : ℝ,
    Tendsto (fun t => ∫ x in Set.Icc a b, |u t x - u₀ x| ^ r)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))

/-- Open question from arXiv:2610.42125 (Abstract, Theorem 1.1, eq. (1.5), Remark 1.2):
Does the optimal algebraic decay estimate (1.5) toward the rarefaction wave `w^R` hold without
the logarithmic factor `[1 + log(2 + t)]` for all `α ∈ (1, 2)`, `uMinus < uPlus`, and
`p ∈ (q_c, ∞]`? -/
theorem main :
    ∀ α : ℝ, 1 < α → α < 2 →
    ∀ uMinus uPlus : ℝ, uMinus < uPlus →
    ∀ p : ENNReal, ENNReal.ofReal (criticalExponent α) < p →
    ∃ C : ℝ, 0 < C ∧
      ∀ u₀ : ℝ → ℝ, ∀ u : ℝ → ℝ → ℝ,
        MemLp u₀ ⊤ volume →
        MemLp (fun x => u₀ x - rarefactionWave uMinus uPlus 0 x) p volume →
        weakLorentzNorm (criticalExponent α)
          (fun x => u₀ x - rarefactionWave uMinus uPlus 0 x) < ⊤ →
        IsBoundedSolution α u₀ u →
        ∀ t : ℝ, 0 ≤ t →
          eLpNorm (fun x => u t x - rarefactionWave uMinus uPlus t x) p volume ≤
            ENNReal.ofReal C *
              (1 + eLpNorm (fun x => u₀ x - rarefactionWave uMinus uPlus 0 x) p volume +
                weakLorentzNorm (criticalExponent α)
                  (fun x => u₀ x - rarefactionWave uMinus uPlus 0 x)) *
              ENNReal.ofReal ((1 + t) ^ (-decayExponent α p)) := by
  sorry

end OMA.S_arxiv_2610_42125
