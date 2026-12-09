import Mathlib

/-!
# Asymptotic of an integral (MO 353644)

For `γ ∈ (0, 1]`, consider the quasiperiodic potential
`V(x) = -(2 - sin(2πx) - sin(2π√2 x))^γ`, the first positive turning point
`a_r = min {a > 0 : V(a) = r}` for `r < 0`, and the integral
`s_r = ∫_0^{a_r} dx / √(2(r - V(x)))` valued in `ℝ≥0∞`.

We formalize the complete asymptotic behavior of `a_r` and `s_r` as `r → 0⁻`:
1. `a_r` is a genuine positive minimum achieving `V(a_r) = r` with
   `c₀ |r|^{-1/(2γ)} ≤ a_r ≤ C₀ |r|^{-1/(2γ)}` as `r → 0⁻`.
2. Universal lower bound: `s_r ≥ c₁ |r|^{-1/(2γ)}` as `r → 0⁻`.
3. Matching sharp `liminf` upper bound: `s_r ≤ C₁ |r|^{-1/(2γ)}` frequently as `r → 0⁻`.
4. No asymptotic upper bound holds as `r → 0⁻`: along a sequence `r_k → 0⁻` of
   record local minima of `V`, `s_{r_k} = ⊤`, `s_r < ⊤` immediately to the left of `r_k`,
   and `s_r → ⊤` as `r → r_k⁻`.
-/

namespace OMA.S_mo_353644

open Filter MeasureTheory Topology
open scoped ENNReal

/-- The potential `V(x) = -(2 - sin(2πx) - sin(2π√2 x))^γ` for `γ ∈ (0, 1]`. -/
noncomputable def V (γ x : ℝ) : ℝ :=
  -((2 - Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * Real.sqrt 2 * x)) ^ γ)

/-- The first positive turning point `a_r = min {a > 0 : V(a) = r}`. -/
noncomputable def a (γ r : ℝ) : ℝ :=
  sInf {x : ℝ | 0 < x ∧ V γ x = r}

/-- The integral `s_r = ∫_0^{a_r} dx / √(2(r - V(x)))`, valued in `ℝ≥0∞` so both
finite convergence and divergence to `+∞` are captured faithfully. -/
noncomputable def s (γ r : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Set.Ioo (0 : ℝ) (a γ r),
    ENNReal.ofReal (1 / Real.sqrt (2 * (r - V γ x)))

/-- Complete asymptotic characterization of `a_r` and `s_r` as `r → 0⁻` for `γ ∈ (0, 1]`. -/
theorem main :
    ∀ γ : ℝ, 0 < γ → γ ≤ 1 →
      (∃ c₀ C₀ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧
        ∀ᶠ r in 𝓝[<] (0 : ℝ),
          0 < a γ r ∧ V γ (a γ r) = r ∧
          c₀ * |r| ^ (-(1 : ℝ) / (2 * γ)) ≤ a γ r ∧
          a γ r ≤ C₀ * |r| ^ (-(1 : ℝ) / (2 * γ))) ∧
      (∃ c₁ : ℝ, 0 < c₁ ∧
        ∀ᶠ r in 𝓝[<] (0 : ℝ),
          ENNReal.ofReal (c₁ * |r| ^ (-(1 : ℝ) / (2 * γ))) ≤ s γ r) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧
        ∃ᶠ r in 𝓝[<] (0 : ℝ),
          s γ r ≤ ENNReal.ofReal (C₁ * |r| ^ (-(1 : ℝ) / (2 * γ)))) ∧
      (∃ rseq : ℕ → ℝ,
        Tendsto rseq atTop (𝓝[<] (0 : ℝ)) ∧
        ∀ k : ℕ,
          s γ (rseq k) = ⊤ ∧
          (∀ᶠ r in 𝓝[<] (rseq k), s γ r < ⊤) ∧
          Tendsto (s γ) (𝓝[<] (rseq k)) (𝓝 (⊤ : ℝ≥0∞))) := by
  sorry

end OMA.S_mo_353644
