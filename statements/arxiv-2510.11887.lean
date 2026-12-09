import Mathlib

/-!
# Norm inflation for the Gabitov–Turitsyn equation below the integrated critical regularity

Source: https://arxiv.org/abs/2510.11887
(M. Kowalski, On ill-posedness for the Gabitov–Turitsyn equation, Introduction: the conjecture
stated just before the definition of norm inflation in H^s).
Credit: @SirMacke

The Gabitov–Turitsyn equation (GT) on `ℝ^d`, with `p ≥ 2` even and net dispersion `⟨γ⟩ ≠ 0`:

  `i u_t + ⟨γ⟩ Δu + ∫₀¹ e^{-iσΔ} [ |e^{iσΔ} u|^p · e^{iσΔ} u ] dσ = 0`,  `u(0) = u₀`.

Conjecture (source): for every `s < s_i = d/2 - 4/p`, norm inflation occurs in `H^s`:
for all `ε > 0` there is smooth initial data `u₀` whose solution `u` satisfies
`‖u₀‖ < ε` and `‖u(T)‖ > ε⁻¹` for some `|T| < ε`.

Conventions and readings (documented choices):
* Fourier transform: Mathlib's `𝓕 f ξ = ∫ e^{-2πi⟨x,ξ⟩} f x dx`.  The source uses the unitary
  transform in the frequency variable `ξ' = 2πξ`, so the Schrödinger group `e^{itΔ}` is the Fourier
  multiplier `exp(-i t |2πξ|²)` and the `H^s` weight `(1 + |ξ'|²)^s` is `(1 + 4π²|ξ|²)^s`.  With
  this the Sobolev norm below agrees with the source's `‖f‖_{H^s}` (Plancherel, unitary in both).
* Norm: the source's definition displays the homogeneous `Ḣ^s` norm, but it is titled
  Norm inflation in `H^s`, every theorem and the remark after it speak of `H^s`, and `Ḣ^s` is
  only defined there for `s > -d/2` while the conjecture covers all `s < s_i` (e.g. the cubic 1D
  case `s < -3/2`).  We use the inhomogeneous `H^s` norm.
* Smooth initial data: Schwartz data (as in the source's own remark on ill-posedness).
  Corresponding solution: a classical solution on the time interval between `0` and `T`,
  jointly smooth in `(t, x)` and Schwartz in `x` with bounds uniform in `t`
  (the smooth solutions given by the local theory for Schwartz data).
-/

open scoped FourierTransform ENNReal

namespace OMA.S_arxiv_2510_11887

/-- Physical space `ℝ^d`. -/
abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The free Schrödinger group `e^{itΔ}`, i.e. the Fourier multiplier `exp(-i t |2πξ|²)`. -/
noncomputable def schrodinger (d : ℕ) (t : ℝ) (f : Rd d → ℂ) : Rd d → ℂ :=
  𝓕⁻ (fun ξ : Rd d =>
    Complex.exp (-(Complex.I * ((t * (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) : ℝ) : ℂ))) * 𝓕 f ξ)

/-- The Laplacian `Δf = ∑ᵢ ∂ᵢ² f`. -/
noncomputable def laplacian (d : ℕ) (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  ∑ i : Fin d, iteratedFDeriv ℝ 2 f x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]

/-- The Gabitov–Turitsyn nonlinearity `∫₀¹ e^{-iσΔ} [ |e^{iσΔ} f|^p · e^{iσΔ} f ] dσ`. -/
noncomputable def gtNonlinearity (d p : ℕ) (f : Rd d → ℂ) (x : Rd d) : ℂ :=
  ∫ σ in (0 : ℝ)..1,
    schrodinger d (-σ)
      (fun y => ((‖schrodinger d σ f y‖ : ℝ) : ℂ) ^ p * schrodinger d σ f y) x

/-- The square of the inhomogeneous Sobolev norm, `‖f‖²_{H^s} = ∫ (1 + |2πξ|²)^s |𝓕 f ξ|² dξ`
(possibly `∞`). -/
noncomputable def sobolevNormSq (d : ℕ) (s : ℝ) (f : Rd d → ℂ) : ℝ≥0∞ :=
  ∫⁻ ξ : Rd d, ENNReal.ofReal ((1 + 4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) ^ s * ‖𝓕 f ξ‖ ^ 2)

/-- `u` is a smooth solution of (GT) with net dispersion `γ` on the time interval `I`:
jointly smooth on `I × ℝ^d`, Schwartz in `x` uniformly for `t ∈ I`, and for every `t ∈ I`, `x`,
`∂ₜ u = i (γ Δu + N(u))`, which is `i uₜ + γ Δu + N(u) = 0`. -/
def IsGTSolution (d p : ℕ) (γ : ℝ) (u : ℝ → Rd d → ℂ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (fun q : ℝ × Rd d => u q.1 q.2) (I ×ˢ Set.univ) ∧
  (∀ k n : ℕ, ∃ C : ℝ, ∀ t ∈ I, ∀ x : Rd d,
    ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (u t) x‖ ≤ C) ∧
  ∀ t ∈ I, ∀ x : Rd d,
    HasDerivWithinAt (fun τ => u τ x)
      (Complex.I * ((γ : ℂ) * laplacian d (u t) x + gtNonlinearity d p (u t) x)) I t

/-- Norm inflation in `H^s` for (GT): for every `ε > 0` there are Schwartz data `u₀` and a time
`|T| < ε` such that the solution `u` with `u(0) = u₀` exists on `[0, T]` (or `[T, 0]`),
`‖u₀‖_{H^s} < ε` and `‖u(T)‖_{H^s} > ε⁻¹`. -/
def NormInflation (d p : ℕ) (γ s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (u₀ : SchwartzMap (Rd d) ℂ) (T : ℝ) (u : ℝ → Rd d → ℂ),
      |T| < ε ∧ IsGTSolution d p γ u (Set.uIcc 0 T) ∧ u 0 = ⇑u₀ ∧
      sobolevNormSq d s u₀ < ENNReal.ofReal (ε ^ 2) ∧
      ENNReal.ofReal ((ε⁻¹) ^ 2) < sobolevNormSq d s (u T)

/-- Conjecture (arXiv 2510.11887): for every dimension `d ≥ 1`, even `p ≥ 2` and net dispersion
`⟨γ⟩ ≠ 0`, norm inflation occurs in `H^s` for every `s < s_i = d/2 - 4/p`. -/
theorem main :
    ∀ (d : ℕ), 1 ≤ d → ∀ (p : ℕ), 2 ≤ p → Even p → ∀ (γ : ℝ), γ ≠ 0 →
      ∀ s : ℝ, s < (d : ℝ) / 2 - 4 / (p : ℝ) → NormInflation d p γ s := by
  sorry

end OMA.S_arxiv_2510_11887
