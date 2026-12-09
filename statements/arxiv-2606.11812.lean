import Mathlib

/-!
# Local and global strong solutions to a reduced model for inviscid micropolar fluids

Source: https://arxiv.org/abs/2606.11812
Credit: @SirMacke

F. Fanelli, P. G. Fernández-Dalgo, M. E. Martínez Martini study on `ℝ²` the system (2)

  ∂ₜu + (u·∇)u + ∇Π = -α ∇^⊥ m,
  ∂ₜm + u·∇m - κ Δm = α ω,        ω = curl u = ∂₁u² - ∂₂u¹,  ∇^⊥ = (-∂₂, ∂₁),
  div u = 0,                       (u, m)|_{t=0} = (u₀, m₀),

with fixed constants `α > 0`, `κ > 0`, in the Besov spaces `B^s_{p,1}(ℝ²)`.
Theorem 1.1 (`p ∈ ]1,+∞[`, `s ≥ 1 + 2/p`) and Theorem 1.2 (`p = +∞`, `s ≥ 1`) give local
solutions `u ∈ C([0,T]; B^s_{p,1})`, `m ∈ C([0,T]; B^{s-1}_{p,1}) ∩ L¹([0,T]; B^{s+1}_{p,1})`,
which are global in the subcritical case `s > 1 + 2/p` under the extra assumptions
(G.1) `1 < p ≤ 2`; (G.2) `2 < p < +∞` and `u₀, m₀ ∈ L²`;
(G.3) `2 < p < +∞` and `ω₀, m₀ ∈ L^{p₀}` for some `p₀ ∈ ]1,2[`;
respectively (for `p = +∞`) `ω₀, m₀ ∈ L^{p₀}` for some `p₀ ∈ ]1,2[`.

Open problem (abstract, and Subsection 6.2, 'A remark on the critical case
`s = 1 + 2/p`, `p ∈ ]1,+∞]`'): 'The global persistence of regularity in the critical setting
`s = 1 + 2/p` remains open.' The paper gives no conjectured answer; we state the positive
answer (global existence in the critical spaces, under the same assumptions as the global
results above), so that a proof or a disproof settles the question. The statement is the
conjunction of the critical endpoint of Theorem 1.1 (`p < +∞`) and of Theorem 1.2 (`p = +∞`).

Formalization choices.
* Besov spaces: the non-homogeneous Littlewood–Paley definition of Subsection 2.1, with a
  cut-off `χ` as in the paper (smooth, radial, supported in `B(0,2)`, equal to `1` near
  `B(0,1)`, radially nonincreasing), `φ(ξ) = χ(ξ) - χ(2ξ)`, `Δ₋₁ = χ(D)`, `Δⱼ = φ(2^{-j}D)`.
  The blocks are written as convolutions with the inverse Fourier transforms of the
  multipliers (Mathlib's convention `e^{2πi⟨x,ξ⟩}`; the space does not depend on this
  normalisation nor on `χ`, and the statement is quantified over every admissible `χ`).
  All regularity indices used here are `≥ 0` with third index `1`, so every space involved
  embeds in `L^p`; a function is in `B^σ_{p,1}` iff it is in `L^p` and its Besov norm
  `∑_{j ≥ -1} 2^{jσ} ‖Δⱼ f‖_{L^p}` is finite. Block `n : ℕ` below is `Δ_{n-1}`.
  Vector fields are in a Besov space when both components are.
* Solutions: the system holds in the sense of distributions on `]0,T[ × ℝ²`, the pressure
  being eliminated by testing the momentum equation with divergence-free test fields
  (as usual for incompressible Euler); `div u = 0` and `ω₀ = curl u₀` are also understood in
  the weak sense. `u` and `m` are jointly measurable, continuous on `[0,T]` with values in
  the Besov spaces above (for the Besov norm), `t ↦ ‖m(t)‖_{B^{s+1}_{p,1}}` is integrable on
  `[0,T]`, and `(u, m)(0) = (u₀, m₀)`. A solution is global when this holds for every `T > 0`.
-/

open MeasureTheory Filter Topology Set FourierTransform
open scoped ENNReal ContDiff

namespace OMA.S_arxiv_2606_11812

/-- The plane `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- An admissible Littlewood–Paley cut-off `χ` (Subsection 2.1): smooth, radial, supported in
`B(0,2)`, equal to `1` in a neighbourhood of `B(0,1)`, nonincreasing along rays. -/
def IsLPCutoff (χ : E2 → ℝ) : Prop :=
  ContDiff ℝ ∞ χ ∧ (∀ x y : E2, ‖x‖ = ‖y‖ → χ x = χ y) ∧
  tsupport χ ⊆ Metric.ball 0 2 ∧ (∃ ε > 0, ∀ x : E2, ‖x‖ < 1 + ε → χ x = 1) ∧
  (∀ e : E2, ‖e‖ = 1 → AntitoneOn (fun r : ℝ => χ (r • e)) (Ici 0))

/-- Fourier multiplier of the block `n`: `χ` for `n = 0` (the block `Δ₋₁`), and
`φ(2^{-j} ξ) = χ(2^{-j} ξ) - χ(2^{1-j} ξ)` for `n = j + 1` (the block `Δⱼ`, `j ≥ 0`). -/
noncomputable def lpMultiplier (χ : E2 → ℝ) : ℕ → E2 → ℝ
  | 0 => χ
  | j + 1 => fun ξ => χ (((2 : ℝ) ^ (-(j : ℤ))) • ξ) - χ (((2 : ℝ) ^ (1 - (j : ℤ))) • ξ)

/-- The dyadic block `Δ_{n-1} f = 𝓕⁻¹(multiplier · 𝓕 f)`, written as the convolution of `f`
with the inverse Fourier transform of the multiplier. -/
noncomputable def dyadicBlock (χ : E2 → ℝ) (n : ℕ) (f : E2 → ℝ) : E2 → ℂ :=
  fun x => ∫ y : E2, 𝓕⁻ (fun ξ : E2 => (lpMultiplier χ n ξ : ℂ)) y * (f (x - y) : ℂ)

/-- The non-homogeneous Besov norm `‖f‖_{B^σ_{p,1}} = ∑_{j ≥ -1} 2^{jσ} ‖Δⱼ f‖_{L^p}`. -/
noncomputable def besovNorm (χ : E2 → ℝ) (σ : ℝ) (p : ℝ≥0∞) (f : E2 → ℝ) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (((n : ℝ) - 1) * σ)) * eLpNorm (dyadicBlock χ n f) p volume

/-- `f ∈ B^σ_{p,1}(ℝ²)` (for `σ ≥ 0`, where `B^σ_{p,1} ⊆ L^p`). -/
def MemBesov (χ : E2 → ℝ) (σ : ℝ) (p : ℝ≥0∞) (f : E2 → ℝ) : Prop :=
  MemLp f p volume ∧ besovNorm χ σ p f < ⊤

/-- Smooth compactly supported test functions on `ℝ²`. -/
def IsTest (θ : E2 → ℝ) : Prop := ContDiff ℝ ∞ θ ∧ HasCompactSupport θ

/-- Smooth test functions compactly supported in `]0,T[ × ℝ²`. -/
def IsSTTest (T : ℝ) (ψ : ℝ × E2 → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Ioo 0 T ×ˢ univ

/-- Partial derivative `∂ᵢ` on `ℝ²` (`i = 0` is `∂₁`, `i = 1` is `∂₂`). -/
noncomputable def dx (i : Fin 2) (θ : E2 → ℝ) : E2 → ℝ :=
  fun x => fderiv ℝ θ x (EuclideanSpace.single i 1)

/-- Time derivative of a function of `(t, x)`. -/
noncomputable def dT (ψ : ℝ × E2 → ℝ) : ℝ × E2 → ℝ :=
  fun z => fderiv ℝ ψ z (1, 0)

/-- Space derivative `∂ᵢ` of a function of `(t, x)`. -/
noncomputable def dX (i : Fin 2) (ψ : ℝ × E2 → ℝ) : ℝ × E2 → ℝ :=
  fun z => fderiv ℝ ψ z (0, EuclideanSpace.single i 1)

/-- `div u₀ = 0` in the sense of distributions (`u₀ i` is the component `u₀^{i+1}`). -/
def WeakDivFree (u₀ : Fin 2 → E2 → ℝ) : Prop :=
  ∀ θ : E2 → ℝ, IsTest θ → ∫ x, ∑ i, u₀ i x * dx i θ x = 0

/-- The vorticity `ω₀ = ∂₁u₀² - ∂₂u₀¹` (in the sense of distributions) belongs to `L^{p₀}`. -/
def VorticityMemLp (u₀ : Fin 2 → E2 → ℝ) (p₀ : ℝ≥0∞) : Prop :=
  ∃ w : E2 → ℝ, MemLp w p₀ volume ∧
    ∀ θ : E2 → ℝ, IsTest θ → ∫ x, w x * θ x = ∫ x, (u₀ 0 x * dx 1 θ x - u₀ 1 x * dx 0 θ x)

/-- `(u, m)` is a solution of system (2) on `[0,T]` with data `(u₀, m₀)`, in the class
`u ∈ C([0,T]; B^s_{p,1})`, `m ∈ C([0,T]; B^{s-1}_{p,1}) ∩ L¹([0,T]; B^{s+1}_{p,1})`.
`u t i` is the component `u^{i+1}` of the velocity at time `t`. -/
def IsSolutionOn (χ : E2 → ℝ) (α κ s : ℝ) (p : ℝ≥0∞) (T : ℝ)
    (u₀ : Fin 2 → E2 → ℝ) (m₀ : E2 → ℝ) (u : ℝ → Fin 2 → E2 → ℝ) (m : ℝ → E2 → ℝ) : Prop :=
  -- joint measurability
  (∀ i, Measurable (Function.uncurry fun t x => u t i x)) ∧
  Measurable (Function.uncurry m) ∧
  -- `u ∈ C([0,T]; B^s_{p,1})`
  (∀ t ∈ Icc 0 T, ∀ i, MemBesov χ s p (u t i)) ∧
  (∀ t₀ ∈ Icc 0 T, ∀ i,
    Tendsto (fun t => besovNorm χ s p (u t i - u t₀ i)) (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
  -- `m ∈ C([0,T]; B^{s-1}_{p,1}) ∩ L¹([0,T]; B^{s+1}_{p,1})`
  (∀ t ∈ Icc 0 T, MemBesov χ (s - 1) p (m t)) ∧
  (∀ t₀ ∈ Icc 0 T,
    Tendsto (fun t => besovNorm χ (s - 1) p (m t - m t₀)) (𝓝[Icc 0 T] t₀) (𝓝 0)) ∧
  (∫⁻ t in Icc 0 T, besovNorm χ (s + 1) p (m t)) < ⊤ ∧
  -- initial data
  (∀ i, u 0 i =ᵐ[volume] u₀ i) ∧ m 0 =ᵐ[volume] m₀ ∧
  -- `div u = 0`
  (∀ θ : ℝ × E2 → ℝ, IsSTTest T θ → ∫ z, ∑ i, u z.1 i z.2 * dX i θ z = 0) ∧
  -- momentum equation `∂ₜu + div (u ⊗ u) + ∇Π = -α ∇^⊥ m`, tested with divergence-free fields
  (∀ ψ : Fin 2 → ℝ × E2 → ℝ, (∀ i, IsSTTest T (ψ i)) → (∀ z, ∑ i, dX i (ψ i) z = 0) →
    ∫ z, (∑ i, u z.1 i z.2 * dT (ψ i) z
      + ∑ i, ∑ j, u z.1 i z.2 * u z.1 j z.2 * dX j (ψ i) z
      - α * m z.1 z.2 * (dX 1 (ψ 0) z - dX 0 (ψ 1) z)) = 0) ∧
  -- microrotation equation `∂ₜm + div (u m) - κ Δm = α curl u`
  (∀ θ : ℝ × E2 → ℝ, IsSTTest T θ →
    ∫ z, (m z.1 z.2 * dT θ z
      + m z.1 z.2 * ∑ i, u z.1 i z.2 * dX i θ z
      + κ * m z.1 z.2 * ∑ i, dX i (dX i θ) z
      + α * (u z.1 0 z.2 * dX 1 θ z - u z.1 1 z.2 * dX 0 θ z)) = 0)

/-- A global solution: `u ∈ C(ℝ₊; B^s_{p,1})`, `m ∈ C(ℝ₊; B^{s-1}_{p,1}) ∩ L¹_loc(ℝ₊; B^{s+1}_{p,1})`. -/
def IsGlobalSolution (χ : E2 → ℝ) (α κ s : ℝ) (p : ℝ≥0∞)
    (u₀ : Fin 2 → E2 → ℝ) (m₀ : E2 → ℝ) (u : ℝ → Fin 2 → E2 → ℝ) (m : ℝ → E2 → ℝ) : Prop :=
  ∀ T : ℝ, 0 < T → IsSolutionOn χ α κ s p T u₀ m₀ u m

/-- Global persistence of the critical regularity `s = 1 + 2/p`, `p ∈ ]1,+∞]` (positive answer to
the question left open in arXiv:2606.11812): the critical cases of Theorems 1.1 and 1.2 hold
globally in time, under the same assumptions as the global results of these theorems. -/
theorem main :
    ∀ χ : E2 → ℝ, IsLPCutoff χ → ∀ α κ : ℝ, 0 < α → 0 < κ →
      -- critical case of Theorem 1.1: `p ∈ ]1,+∞[`, `s = 1 + 2/p`, under (G.1), (G.2) or (G.3)
      (∀ p : ℝ, 1 < p → ∀ (u₀ : Fin 2 → E2 → ℝ) (m₀ : E2 → ℝ),
        WeakDivFree u₀ →
        (∀ i, MemBesov χ (1 + 2 / p) (ENNReal.ofReal p) (u₀ i)) →
        MemBesov χ (2 / p) (ENNReal.ofReal p) m₀ →
        (p ≤ 2 ∨
          (2 < p ∧ (∀ i, MemLp (u₀ i) 2 volume) ∧ MemLp m₀ 2 volume) ∨
          (2 < p ∧ ∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < 2 ∧
            VorticityMemLp u₀ (ENNReal.ofReal p₀) ∧ MemLp m₀ (ENNReal.ofReal p₀) volume)) →
        ∃ (u : ℝ → Fin 2 → E2 → ℝ) (m : ℝ → E2 → ℝ),
          IsGlobalSolution χ α κ (1 + 2 / p) (ENNReal.ofReal p) u₀ m₀ u m) ∧
      -- critical case of Theorem 1.2: `p = +∞`, `s = 1`, with `ω₀, m₀ ∈ L^{p₀}`, `p₀ ∈ ]1,2[`
      (∀ (u₀ : Fin 2 → E2 → ℝ) (m₀ : E2 → ℝ),
        WeakDivFree u₀ →
        (∀ i, MemBesov χ 1 ⊤ (u₀ i)) →
        MemBesov χ 0 ⊤ m₀ →
        (∃ p₀ : ℝ, 1 < p₀ ∧ p₀ < 2 ∧
          VorticityMemLp u₀ (ENNReal.ofReal p₀) ∧ MemLp m₀ (ENNReal.ofReal p₀) volume) →
        ∃ (u : ℝ → Fin 2 → E2 → ℝ) (m : ℝ → E2 → ℝ),
          IsGlobalSolution χ α κ 1 ⊤ u₀ m₀ u m) := by
  sorry

end OMA.S_arxiv_2606_11812
