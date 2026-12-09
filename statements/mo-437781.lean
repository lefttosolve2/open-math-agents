import Mathlib

/-!
# MO 437781: Moyal products of exponentials

Ref: https://mathoverflow.net/questions/437781

On phase space `ℝ^d × ℝ^d` with the canonical symplectic form
`ω((q₁, p₁), (q₂, p₂)) = q₁ · p₂ - p₁ · q₂`, a symbol in the unital Moyal–Wiener
algebra `ℂ ⊕ F L¹(ℝ^{2d})` is represented by a constant term `c : ℂ` and an
integrable Fourier density `u : ℝ^{2d} → ℂ` via
`f(z) = c + ∫ ξ, u(ξ) exp(i ⟨ξ, z⟩) dξ`.

On plane waves `e_ξ(z) = exp(i ⟨ξ, z⟩)`, the Moyal `⋆`-product with parameter
`ħ : ℝ` satisfies `e_ξ ⋆_ħ e_η = exp(-i ħ ω(ξ, η) / 2) e_{ξ+η}`. Extending
bilinearly gives the twisted-convolution Moyal product on `ℂ ⊕ F L¹(ℝ^{2d})`,
which coincides with the ordinary pointwise product at `ħ = 0` and with the
standard integral and differential Moyal `⋆`-product on Schwartz symbols.

We formalize Sharan's product formula and the companion claims from MO 437781:
for every `d : ℕ`, `ħ : ℝ`, `t : ℝ`, and `H` in the unital Moyal–Wiener algebra:
1. `pointwiseExp` represents `z ↦ exp(-i t H(z) / n)` exactly for all `n ≥ 1`.
2. Sharan's `O(1/n²)` single-step estimate holds uniformly in `z`:
   `‖exp⋆(-i t H / n)(z) - exp(-i t H(z) / n)‖ ≤ C / n²`.
3. The `n`-fold Moyal `⋆`-product `(exp(-i t H / n))⋆ⁿ` converges uniformly on
   all of `ℝ^{2d}` to the Moyal star-exponential
   `exp⋆(-i t H)(z) = ∑' k, (k!)⁻¹ ((-i t H)⋆ᵏ)(z)`.
4. `t ↦ exp⋆(-i t H)(z)` solves the Moyal evolution equation
   `∂_t F_t = -i H ⋆ F_t` with `F_0 = 1`.
-/

namespace OMA.S_mo_437781

/-- Canonical `2d`-dimensional phase space `ℝ^d × ℝ^d` with `(q, p)` coordinates. -/
abbrev PhaseSpace (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

/-- Euclidean inner product on `PhaseSpace d`. -/
def phaseDot {d : ℕ} (x y : PhaseSpace d) : ℝ :=
  ∑ i : Fin d, (x.1 i * y.1 i + x.2 i * y.2 i)

/-- Standard symplectic form `ω((q₁, p₁), (q₂, p₂)) = q₁ · p₂ - p₁ · q₂`. -/
def symplecticForm {d : ℕ} (x y : PhaseSpace d) : ℝ :=
  ∑ i : Fin d, (x.1 i * y.2 i - x.2 i * y.1 i)

/-- A symbol in the unital Moyal–Wiener algebra `ℂ ⊕ F L¹(ℝ^{2d})`, specified by
its constant term `const` and its Fourier density `freq`. -/
structure WienerSymbol (d : ℕ) where
  const : ℂ
  freq : PhaseSpace d → ℂ

/-- Membership predicate in the unital Moyal–Wiener algebra (`freq ∈ L¹`). -/
def IsWiener {d : ℕ} (f : WienerSymbol d) : Prop :=
  MeasureTheory.Integrable f.freq MeasureTheory.volume

/-- Scalar multiplication on `WienerSymbol d`. -/
def smulSymbol {d : ℕ} (c : ℂ) (f : WienerSymbol d) : WienerSymbol d where
  const := c * f.const
  freq := fun ξ => c * f.freq ξ

/-- Pointwise evaluation `f(z) = f.const + ∫ ξ, f.freq ξ * exp(i ⟨ξ, z⟩)`. -/
noncomputable def eval {d : ℕ} (f : WienerSymbol d) (z : PhaseSpace d) : ℂ :=
  f.const + ∫ ξ : PhaseSpace d, f.freq ξ * Complex.exp (Complex.I * (phaseDot ξ z : ℂ))

/-- Symplectic twisted convolution on `ℝ^{2d}` corresponding to the Moyal
`⋆`-product with deformation parameter `ħ : ℝ`. At `ħ = 0` this reduces to
ordinary convolution (pointwise multiplication of symbols). -/
noncomputable def twistedConv {d : ℕ} (ħ : ℝ) (u v : PhaseSpace d → ℂ) :
    PhaseSpace d → ℂ :=
  fun ζ =>
    ∫ ξ : PhaseSpace d,
      u ξ * v (ζ - ξ) *
        Complex.exp (-(Complex.I * (ħ : ℂ) / 2) * (symplecticForm ξ (ζ - ξ) : ℂ))

/-- Moyal `⋆`-product on `WienerSymbol d` with parameter `ħ : ℝ`. -/
noncomputable def moyalMul {d : ℕ} (ħ : ℝ) (f g : WienerSymbol d) : WienerSymbol d where
  const := f.const * g.const
  freq := fun ζ => f.const * g.freq ζ + g.const * f.freq ζ + twistedConv ħ f.freq g.freq ζ

/-- Iterated Moyal `⋆`-power `f⋆ᵏ` with `f⋆⁰ = 1`. -/
noncomputable def moyalPow {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) : ℕ → WienerSymbol d
  | 0 => ⟨1, fun _ => 0⟩
  | n + 1 => moyalMul ħ (moyalPow ħ f n) f

/-- Moyal star-exponential symbol `exp⋆(f) = ∑_{k=0}^∞ (k!)⁻¹ f⋆ᵏ`.
At `ħ = 0` this is the ordinary pointwise exponential `exp(f)`. -/
noncomputable def moyalExp {d : ℕ} (ħ : ℝ) (f : WienerSymbol d) : WienerSymbol d where
  const := Complex.exp f.const
  freq := fun ξ => ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * (moyalPow ħ f k).freq ξ

/-- Pointwise evaluation of the Moyal star-exponential series
`∑' k, (k!)⁻¹ (f⋆ᵏ)(z)`. -/
noncomputable def moyalExpSeries {d : ℕ} (ħ : ℝ) (f : WienerSymbol d)
    (z : PhaseSpace d) : ℂ :=
  ∑' k : ℕ, ((k.factorial : ℂ)⁻¹) * eval (moyalPow ħ f k) z

theorem main :
    ∀ (d : ℕ) (ħ : ℝ) (H : WienerSymbol d), IsWiener H →
      (∀ (t : ℝ) (n : ℕ), 1 ≤ n →
        IsWiener (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) ∧
        ∀ z : PhaseSpace d,
          eval (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) z =
            Complex.exp (-Complex.I * (t : ℂ) * eval H z / (n : ℂ))) ∧
      (∀ (t : ℝ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ z : PhaseSpace d,
        ‖moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H) z -
          eval (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) z‖ ≤
            C / (n : ℝ) ^ 2) ∧
      (∀ (t : ℝ) (ε : ℝ), 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : PhaseSpace d,
        ‖eval (moyalPow ħ
            (moyalExp 0 (smulSymbol (-Complex.I * (t : ℂ) / (n : ℂ)) H)) n) z -
          moyalExpSeries ħ (smulSymbol (-Complex.I * (t : ℂ)) H) z‖ < ε) ∧
      (∀ z : PhaseSpace d,
        moyalExpSeries ħ (smulSymbol (-Complex.I * ((0 : ℝ) : ℂ)) H) z = 1 ∧
        ∀ t : ℝ,
          HasDerivAt
            (fun s : ℝ => moyalExpSeries ħ (smulSymbol (-Complex.I * (s : ℂ)) H) z)
            (eval (moyalMul ħ (smulSymbol (-Complex.I) H)
              (moyalExp ħ (smulSymbol (-Complex.I * (t : ℂ)) H))) z) t) := by
  sorry

end OMA.S_mo_437781
