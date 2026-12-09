import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# MathOverflow 255704: Positive and Negative parts of functions in Schrödinger `U_Δ^p` spaces

Source: https://mathoverflow.net/questions/255704
Author: Matt Rosenzweig (2016-11-26)

For a complex Hilbert space `H` and `1 < p < ∞`, a `U^p(ℝ; H)`-atom is a step function
`a(t) = ∑_k 1_{[t_k, t_{k+1})}(t) a_k` associated with a partition `{t_k}` of `ℝ` and vectors
`a_k ∈ H` with `∑_k ‖a_k‖_H^p = 1`. The atomic space `U^p(ℝ; H)` consists of functions
`u = ∑_λ c_λ a_λ` with `c_λ ∈ ℂ` and `∑_λ |c_λ| < ∞`, equipped with
`‖u‖_{U^p} = inf ∑_λ |c_λ|`. For `H = L²(ℝ^d; ℂ)` and the free Schrödinger propagator
`S(t) = e^{i t Δ}` (solving `i u_t + Δ u = 0`), set `U_Δ^p = {u : S(-t) u(t) ∈ U^p}` with norm
`‖u‖_{U_Δ^p} = ‖t ↦ S(-t) u(t)‖_{U^p}`.

Question 1: For the space-time Fourier transform `𝓕_{t,x}` on `ℝ × ℝ^d` and the spatial Fourier
transform `𝓕_x` on `ℝ^d`, if we define either `v = 𝓕_{t,x}⁻¹[Re(𝓕_{t,x}[u])⁺]` or
`v(t) = 𝓕_x⁻¹[Re(𝓕_x[u(t)])⁺]`, does an estimate `‖v‖_{U_Δ^p} ≲ ‖u‖_{U_Δ^p}` hold with an
implicit constant independent of `u`?
-/

namespace OMA.S_mo_255704

/-- The spatial complex Hilbert space `L²(ℝ^d; ℂ)`. -/
abbrev SpatialL2 (d : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (Fin d → ℝ))

/-- The space-time complex Hilbert space `L²(ℝ × ℝ^d; ℂ)`. -/
abbrev SpacetimeL2 (d : ℕ) : Type :=
  MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure (ℝ × (Fin d → ℝ)))

/-- A strictly increasing finite partition `t₀ < t₁ < ⋯ < t_K` of `ℝ` induces the half-open step
function `a(s) = ∑_{k < K} 1_{[t_k, t_{k+1})}(s) φ_k` (supported on `[t₀, t_K)`), which is a
`U^p(ℝ; H)`-atom when `∑_{k < K} ‖φ_k‖_H^p = 1` (Hadac–Herr–Koch `U^p` atom, allowing also a
semi-infinite final ray `[t_K, ∞)` via an optional tail vector `φ_∞`). -/
def IsUPAtom {H : Type*} [NormedAddCommGroup H] (p : ℝ) (a : ℝ → H) : Prop :=
  ∃ (K : ℕ) (τ : Fin (K + 1) → ℝ) (φ : Fin K → H) (φTail : H),
    StrictMono τ ∧
    (∑ k : Fin K, ‖φ k‖ ^ p) + ‖φTail‖ ^ p = 1 ∧
    ∀ s : ℝ, a s =
      (∑ k : Fin K,
        (Set.Ico (τ k.castSucc) (τ k.succ)).indicator (fun _ => φ k) s) +
      (Set.Ici (τ (Fin.last K))).indicator (fun _ => φTail) s

/-- `c : ℕ → ℂ` and `a : ℕ → ℝ → H` form an atomic `U^p(ℝ; H)`-decomposition of `u : ℝ → H`. -/
def IsUPDecomposition {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : ℝ) (u : ℝ → H) (c : ℕ → ℂ) (a : ℕ → ℝ → H) : Prop :=
  Summable (fun m : ℕ => ‖c m‖) ∧
  (∀ m : ℕ, IsUPAtom p (a m)) ∧
  ∀ s : ℝ, HasSum (fun m : ℕ => c m • a m s) (u s)

/-- Membership in the atomic space `U^p(ℝ; H)`. -/
def MemUP {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : ℝ) (u : ℝ → H) : Prop :=
  ∃ (c : ℕ → ℂ) (a : ℕ → ℝ → H), IsUPDecomposition p u c a

/-- The atomic norm `‖u‖_{U^p} = inf { ∑_m |c_m| : u = ∑_m c_m a_m }` on `U^p(ℝ; H)`. -/
noncomputable def uPNorm {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (p : ℝ) (u : ℝ → H) : ℝ :=
  sInf {r : ℝ | ∃ (c : ℕ → ℂ) (a : ℕ → ℝ → H),
    IsUPDecomposition p u c a ∧ r = ∑' m : ℕ, ‖c m‖}

/-- `𝓕_x : L²(ℝ^d; ℂ) ≃ₗᵢ[ℂ] L²(ℝ^d; ℂ)` is the unitary Plancherel spatial Fourier transform
agreeing with `ξ ↦ ∫_{ℝ^d} e^{-2 π i x · ξ} f(x) dx` on `L¹(ℝ^d) ∩ L²(ℝ^d)`. -/
def IsSpatialFourier {d : ℕ} (Fx : SpatialL2 d ≃ₗᵢ[ℂ] SpatialL2 d) : Prop :=
  ∀ f : SpatialL2 d, MeasureTheory.Integrable f MeasureTheory.volume →
    ∀ᵐ ξ : Fin d → ℝ ∂MeasureTheory.volume,
      Fx f ξ = ∫ x : Fin d → ℝ,
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(∑ j : Fin d, x j * ξ j)) * f x

/-- `𝓕_{t,x} : L²(ℝ × ℝ^d; ℂ) ≃ₗᵢ[ℂ] L²(ℝ × ℝ^d; ℂ)` is the unitary Plancherel space-time Fourier
transform agreeing with `(τ, ξ) ↦ ∫_{ℝ × ℝ^d} e^{-2 π i (t τ + x · ξ)} U(t, x) d(t, x)` on
`L¹(ℝ × ℝ^d) ∩ L²(ℝ × ℝ^d)`. -/
def IsSpacetimeFourier {d : ℕ} (Ftx : SpacetimeL2 d ≃ₗᵢ[ℂ] SpacetimeL2 d) : Prop :=
  ∀ U : SpacetimeL2 d, MeasureTheory.Integrable U MeasureTheory.volume →
    ∀ᵐ q : ℝ × (Fin d → ℝ) ∂MeasureTheory.volume,
      Ftx U q = ∫ z : ℝ × (Fin d → ℝ),
        Complex.exp (-2 * ↑Real.pi * Complex.I *
          ↑(z.1 * q.1 + ∑ j : Fin d, z.2 j * q.2 j)) * U z

/-- `S : ℝ → (L²(ℝ^d; ℂ) →L[ℂ] L²(ℝ^d; ℂ))` is the free Schrödinger propagator `S(t) = e^{i t Δ}`
for `i u_t + Δ u = 0`, characterized in Fourier variables by multiplication by
`e^{-4 π² i t |ξ|²}`. -/
def IsSchrodingerPropagator {d : ℕ} (Fx : SpatialL2 d ≃ₗᵢ[ℂ] SpatialL2 d)
    (S : ℝ → SpatialL2 d →L[ℂ] SpatialL2 d) : Prop :=
  ∀ (t : ℝ) (f : SpatialL2 d),
    ∀ᵐ ξ : Fin d → ℝ ∂MeasureTheory.volume,
      Fx (S t f) ξ =
        Complex.exp (-4 * (↑Real.pi) ^ 2 * Complex.I * ↑t * ↑(∑ j : Fin d, (ξ j) ^ 2)) *
          Fx f ξ

/-- Membership in `U_Δ^p = {u : ℝ → L²(ℝ^d; ℂ) | (t ↦ S(-t) u(t)) ∈ U^p}`. -/
def MemUDeltaP {d : ℕ} (S : ℝ → SpatialL2 d →L[ℂ] SpatialL2 d)
    (p : ℝ) (u : ℝ → SpatialL2 d) : Prop :=
  MemUP p (fun t : ℝ => S (-t) (u t))

/-- The `U_Δ^p` norm `‖u‖_{U_Δ^p} = ‖t ↦ S(-t) u(t)‖_{U^p}`. -/
noncomputable def uDeltaPNorm {d : ℕ} (S : ℝ → SpatialL2 d →L[ℂ] SpatialL2 d)
    (p : ℝ) (u : ℝ → SpatialL2 d) : ℝ :=
  uPNorm p (fun t : ℝ => S (-t) (u t))

/-- `g⁺` represents the positive part `x ↦ (max (Re (g x)) 0 : ℂ)` in `L²`. -/
def IsPosRealPartL2 {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (g gPos : MeasureTheory.Lp ℂ 2 μ) : Prop :=
  ∀ᵐ x : α ∂μ, gPos x = ((max (g x).re 0 : ℝ) : ℂ)

/-- `U ∈ L²(ℝ × ℝ^d; ℂ)` agrees a.e. in time with the curve `u : ℝ → L²(ℝ^d; ℂ)`. -/
def RepresentsTimeSlices {d : ℕ} (u : ℝ → SpatialL2 d) (U : SpacetimeL2 d) : Prop :=
  ∀ᵐ t : ℝ ∂MeasureTheory.volume, ∀ᵐ x : Fin d → ℝ ∂MeasureTheory.volume,
    U (t, x) = u t x

/-- Uniform `U_Δ^p` boundedness `‖v‖_{U_Δ^p} ≤ C ‖u‖_{U_Δ^p}` for the space-time Fourier positive
real part operator `v = 𝓕_{t,x}⁻¹[Re(𝓕_{t,x}[u])⁺]`. -/
def HasSpacetimeFourierPosBound {d : ℕ} (Ftx : SpacetimeL2 d ≃ₗᵢ[ℂ] SpacetimeL2 d)
    (S : ℝ → SpatialL2 d →L[ℂ] SpatialL2 d) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : ℝ → SpatialL2 d) (U W : SpacetimeL2 d),
      MemUDeltaP S p u →
      RepresentsTimeSlices u U →
      IsPosRealPartL2 (Ftx U) W →
      ∃ v : ℝ → SpatialL2 d,
        RepresentsTimeSlices v (Ftx.symm W) ∧
        MemUDeltaP S p v ∧
        uDeltaPNorm S p v ≤ C * uDeltaPNorm S p u

/-- Uniform `U_Δ^p` boundedness `‖v‖_{U_Δ^p} ≤ C ‖u‖_{U_Δ^p}` for the spatial Fourier positive real
part operator `v(t) = 𝓕_x⁻¹[Re(𝓕_x[u(t)])⁺]`. -/
def HasSpatialFourierPosBound {d : ℕ} (Fx : SpatialL2 d ≃ₗᵢ[ℂ] SpatialL2 d)
    (S : ℝ → SpatialL2 d →L[ℂ] SpatialL2 d) (p : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (u : ℝ → SpatialL2 d) (w : ℝ → SpatialL2 d),
      MemUDeltaP S p u →
      (∀ t : ℝ, IsPosRealPartL2 (Fx (u t)) (w t)) →
      MemUDeltaP S p (fun t : ℝ => Fx.symm (w t)) ∧
      uDeltaPNorm S p (fun t : ℝ => Fx.symm (w t)) ≤ C * uDeltaPNorm S p u

/-- For `d ≥ 1`, `1 < p < ∞`, and the Schrödinger atomic space `U_Δ^p(ℝ; L²(ℝ^d; ℂ))`, does the
uniform estimate `‖v‖_{U_Δ^p} ≲ ‖u‖_{U_Δ^p}` hold for either the space-time Fourier positive-part
operator `v = 𝓕_{t,x}⁻¹[Re(𝓕_{t,x}[u])⁺]` or the spatial Fourier positive-part operator
`v(t) = 𝓕_x⁻¹[Re(𝓕_x[u(t)])⁺]`? -/
theorem main :
    ∀ d : ℕ, 1 ≤ d →
      ∀ p : ℝ, 1 < p →
        ∀ (Fx : SpatialL2 d ≃ₗᵢ[ℂ] SpatialL2 d)
          (Ftx : SpacetimeL2 d ≃ₗᵢ[ℂ] SpacetimeL2 d)
          (S : ℝ → SpatialL2 d →L[ℂ] SpatialL2 d),
          IsSpatialFourier Fx →
          IsSpacetimeFourier Ftx →
          IsSchrodingerPropagator Fx S →
          HasSpacetimeFourierPosBound Ftx S p ∨ HasSpatialFourierPosBound Fx S p := by
  sorry

end OMA.S_mo_255704
