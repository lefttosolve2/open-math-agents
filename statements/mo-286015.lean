import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# MathOverflow 286015: Zak transform and VMO

Source: https://mathoverflow.net/questions/286015

For `f ∈ L¹(ℝ) ∩ L²(ℝ)`, its Fourier transform is
`f̂(ω) = ∫_{ℝ} f(x) e^{-2π i x ω} dx` and its quasi-periodic Zak transform is
`Zf(x, ω) = ∑_{k ∈ ℤ} f(x + k) e^{-2π i k ω}`. Asked whether `f, f̂ ∈ VMO(ℝ)` implies
`Zf ∈ VMO_loc(ℝ²)` (in particular when `f`, `f̂`, and `Zf` all belong to `L^∞`, and hence also
whether `f, f̂ ∈ VMO(ℝ)` implies `Zf ∈ VMO(ℝ²)`).
-/

namespace OMA.S_mo_286015

open MeasureTheory Set

/-- Unitary Fourier transform `f̂(ω) = ∫_{ℝ} f(x) e^{-2π i x ω} dx` on `ℝ`. -/
noncomputable def fourierTransform (f : ℝ → ℂ) (ω : ℝ) : ℂ :=
  ∫ x : ℝ, f x * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ω : ℂ))

/-- Quasi-periodic Zak transform `Zf(x, ω) = ∑_{k ∈ ℤ} f(x + k) e^{-2π i k ω}` on `ℝ²`. -/
noncomputable def zakTransform (f : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  ∑' k : ℤ, f (p.1 + (k : ℝ)) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ))

/-- Integral average `f_I = |I|⁻¹ ∫_I f` over a closed interval `I = [a, b] ⊂ ℝ`. -/
noncomputable def intervalAvg (f : ℝ → ℂ) (a b : ℝ) : ℂ :=
  ((b - a)⁻¹ : ℝ) • ∫ x in Icc a b, f x

/-- Mean oscillation `|I|⁻¹ ∫_I ‖f(x) - f_I‖ dx` over `I = [a, b] ⊂ ℝ`. -/
noncomputable def meanOsc1D (f : ℝ → ℂ) (a b : ℝ) : ℝ :=
  (b - a)⁻¹ * ∫ x in Icc a b, ‖f x - intervalAvg f a b‖

/-- Bounded mean oscillation `f ∈ BMO(ℝ)`. -/
def InBMO1D (f : ℝ → ℂ) : Prop :=
  LocallyIntegrable f volume ∧
    ∃ C : ℝ, ∀ a b : ℝ, a < b → meanOsc1D f a b ≤ C

/-- Sarason's space `VMO(ℝ)` of functions of vanishing mean oscillation on `ℝ`. -/
def InVMO1D (f : ℝ → ℂ) : Prop :=
  InBMO1D f ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ a b : ℝ, a < b → b - a < δ → meanOsc1D f a b < ε

/-- Closed axis-parallel square `[x₀, x₀ + r] × [ω₀, ω₀ + r] ⊂ ℝ²` of side length `r`. -/
def square2D (x₀ ω₀ r : ℝ) : Set (ℝ × ℝ) :=
  Icc x₀ (x₀ + r) ×ˢ Icc ω₀ (ω₀ + r)

/-- Integral average `F_Q = |Q|⁻¹ ∫_Q F` over `Q = square2D x₀ ω₀ r`. -/
noncomputable def squareAvg (F : ℝ × ℝ → ℂ) (x₀ ω₀ r : ℝ) : ℂ :=
  ((r ^ 2)⁻¹ : ℝ) • ∫ p in square2D x₀ ω₀ r, F p

/-- Mean oscillation `|Q|⁻¹ ∫_Q ‖F(p) - F_Q‖ dp` over `Q = square2D x₀ ω₀ r`. -/
noncomputable def meanOsc2D (F : ℝ × ℝ → ℂ) (x₀ ω₀ r : ℝ) : ℝ :=
  (r ^ 2)⁻¹ * ∫ p in square2D x₀ ω₀ r, ‖F p - squareAvg F x₀ ω₀ r‖

/-- Bounded mean oscillation `F ∈ BMO(U)` over squares contained in a bounded open `U ⊂ ℝ²`. -/
def InBMOOn2D (F : ℝ × ℝ → ℂ) (U : Set (ℝ × ℝ)) : Prop :=
  ∃ C : ℝ, ∀ x₀ ω₀ r : ℝ, 0 < r → square2D x₀ ω₀ r ⊆ U → meanOsc2D F x₀ ω₀ r ≤ C

/-- Vanishing mean oscillation `F ∈ VMO(U)` on a bounded open set `U ⊂ ℝ²`. -/
def InVMOOn2D (F : ℝ × ℝ → ℂ) (U : Set (ℝ × ℝ)) : Prop :=
  InBMOOn2D F U ∧
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x₀ ω₀ r : ℝ, 0 < r → r < δ → square2D x₀ ω₀ r ⊆ U → meanOsc2D F x₀ ω₀ r < ε

/-- Local vanishing mean oscillation `F ∈ VMO_loc(ℝ²)` (implied by global `VMO(ℝ²)`). -/
def InVMOLoc2D (F : ℝ × ℝ → ℂ) : Prop :=
  LocallyIntegrable F volume ∧
    ∀ U : Set (ℝ × ℝ), IsOpen U → Bornology.IsBounded U → InVMOOn2D F U

/-- MathOverflow 286015: for `f ∈ L¹(ℝ) ∩ L²(ℝ)` with `f, f̂, Zf ∈ L^∞`, does
`f, f̂ ∈ VMO(ℝ)` imply `Zf ∈ VMO_loc(ℝ²)`? -/
theorem main :
    ∀ f : ℝ → ℂ,
      Integrable f volume →
      MemLp f 2 volume →
      MemLp f ⊤ volume →
      MemLp (fourierTransform f) ⊤ volume →
      MemLp (zakTransform f) ⊤ volume →
      InVMO1D f →
      InVMO1D (fourierTransform f) →
      InVMOLoc2D (zakTransform f) := by
  sorry

end OMA.S_mo_286015
