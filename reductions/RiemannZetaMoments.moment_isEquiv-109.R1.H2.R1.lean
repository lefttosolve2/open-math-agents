import OMAReductions.R_RiemannZetaMoments_moment_isEquiv_109_R1

-- Credit: @Oceanswave

/-!
# Reduction R1 of `RiemannZetaMoments.moment_isEquiv-109.R1.H2`

Transforms the cubic phase-cancellation integral `∫₀ᵀ Re(W(t)³) dt = o(T log⁹ T)` into Conrey and
Ghosh's explicit oscillatory triple Dirichlet-polynomial sum on `[2π, T]`:
* `H1`: exact triple-sum amplitude–phase separation of `Re(W(t)³)` together with zero-zone
  excision on `[0, 2π)`, proving for all `T ≥ 2π` that `∫₀ᵀ Re(W(t)³) dt` equals the integral over
  `[2π, T]` of the explicit oscillatory triple sum with real amplitude
  `d(a+1)d(b+1)d(c+1) / √((a+1)(b+1)(c+1))` and phase
  `Re(Φ(t)³ exp(-i t log((a+1)(b+1)(c+1))))`;
* `H2`: cancellation `o(T log⁹ T)` of the resulting oscillatory triple-sum integral on `[2π, T]`.
-/

namespace OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H2_R1

open Complex Filter Real MeasureTheory Topology
open scoped ComplexConjugate

/-- Exact zero-zone excision and amplitude–phase triple-sum identity for `∫₀ᵀ Re(W(t)³) dt`
for all `T ≥ 2π`. -/
def H1 : Prop :=
  let s := fun t : ℝ => (1 / 2 : ℂ) + I * t
  let Φ := fun t : ℝ => Gammaℝ (s t) / conj (Gammaℝ (s t))
  let W := fun t : ℝ =>
    Φ t * ∑ n ∈ Finset.range ⌊t / (2 * π)⌋₊,
      ((n + 1).divisors.card : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s t)
  let tripleSum := fun t : ℝ =>
    ∑ a ∈ Finset.range ⌊t / (2 * π)⌋₊,
      ∑ b ∈ Finset.range ⌊t / (2 * π)⌋₊,
        ∑ c ∈ Finset.range ⌊t / (2 * π)⌋₊,
          (((a + 1).divisors.card * (b + 1).divisors.card * (c + 1).divisors.card : ℕ) : ℝ) /
            Real.sqrt (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) *
            (Φ t ^ 3 * Complex.exp (-I * (t : ℂ) *
              (Real.log (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) : ℂ))).re
  ∀ T : ℝ, 2 * π ≤ T →
    (∫ t in (0 : ℝ)..T, ((W t) ^ 3).re) = ∫ t in (2 * π)..T, tripleSum t

/-- Oscillatory cancellation `o(T log⁹ T)` for the expanded Conrey–Ghosh cubic divisor
Dirichlet polynomial integrated over `[2π, T]`. -/
def H2 : Prop :=
  let s := fun t : ℝ => (1 / 2 : ℂ) + I * t
  let Φ := fun t : ℝ => Gammaℝ (s t) / conj (Gammaℝ (s t))
  let tripleSum := fun t : ℝ =>
    ∑ a ∈ Finset.range ⌊t / (2 * π)⌋₊,
      ∑ b ∈ Finset.range ⌊t / (2 * π)⌋₊,
        ∑ c ∈ Finset.range ⌊t / (2 * π)⌋₊,
          (((a + 1).divisors.card * (b + 1).divisors.card * (c + 1).divisors.card : ℕ) : ℝ) /
            Real.sqrt (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) *
            (Φ t ^ 3 * Complex.exp (-I * (t : ℂ) *
              (Real.log (((a + 1) * (b + 1) * (c + 1) : ℕ) : ℝ) : ℂ))).re
  Tendsto (fun T => (∫ t in (2 * π)..T, tripleSum t) / (T * Real.log T ^ 9))
    atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1.H2 := by
  intro h1 h2
  refine h2.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * π)] with T hT
  rw [h1 T hT]

end OMA.R_RiemannZetaMoments_moment_isEquiv_109_R1_H2_R1
