import OMAReductions.R_Gilbreath_gilbreath_conjecture_R3_H2_R1

-- Reduction Gilbreath.gilbreath_conjecture.R3.H2.R1.H2.R1 of step Gilbreath.gilbreath_conjecture.R3.H2.R1.H2.
-- Credit: @scootermi
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.

/-!
# Dudek's prime-in-interval theorem, split into Hadamard input and analytic core

The step is Dudek's theorem (Int. J. Number Theory 11 (2015), Thm 1.1): assuming the Riemann
hypothesis, every real `x ≥ 2` has a prime in `(x - (4/π)√x log x, x]`.

Dudek's proof runs through the explicit formula for the Riemann ξ function
`ξ(s) = (s (s - 1) Λ₀(s) + 1) / 2 = s (s - 1) Λ(s) / 2`, written inline below with Mathlib's
`completedRiemannZeta₀`. The classical inputs are split off as separate steps:

* `H1`: Hadamard's factorisation theorem for entire functions of order at most one, in
  logarithmic-derivative form: the zeros `ρ` (listed with multiplicity, all of them listed) have
  `∑ |ρ|⁻² < ∞`, and `f'/f (s) = B + ∑ (1/(s - ρ) + 1/ρ)` away from the zeros.
  A Lean proof exists in PrimeNumberTheoremAnd (Apache 2.0, M. Cipollina et al.).
* `H2`: ξ has order at most one, in the growth form used by `H1`.
  Also proved in PrimeNumberTheoremAnd (`riemannXi_entireOfOrderAtMost_one`).
* `H3`: the series for the digamma function, `ψ(z) + γ = ∑ (1/(n+1) - 1/(n+z))`.
  Also proved in PrimeNumberTheoremAnd (`Complex.hasSum_digamma`).
* `H4`: the analytic core. It takes the Hadamard expansion of ξ and the digamma series as
  hypotheses and derives Dudek's theorem under RH (Weil explicit formula with a Fejér-type
  weight, the zero sum bounded using RH, and a finite check for small `x`). The hypotheses are
  exactly the classical inputs moved out into `H1`–`H3`, so `H4` is the new mathematics.

`main` instantiates `H1` at ξ (entire, with `ξ(0) = 1/2`) using `H2`, then applies `H4`.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R3_H2_R1_H2_R1

/-- Hadamard, genus one: an entire `f` of order at most one with `f 0 ≠ 0` has its zeros
`ρ i` (with multiplicity) square-summable in reciprocal, and `f'/f = B + ∑ (1/(s-ρ) + 1/ρ)`. -/
def H1 : Prop := ∀ f : ℂ → ℂ, Differentiable ℂ f → f 0 ≠ 0 →
    (∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ, ‖f z‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε))) →
    ∃ (ι : Type) (ρ : ι → ℂ) (B : ℂ), Countable ι ∧ (∀ i, f (ρ i) = 0) ∧
      (∀ s : ℂ, f s = 0 → ∃ i, ρ i = s) ∧ Summable (fun i => ‖ρ i‖⁻¹ ^ 2) ∧
      ∀ s : ℂ, f s ≠ 0 → logDeriv f s = B + ∑' i, (1 / (s - ρ i) + 1 / ρ i)

/-- The Riemann ξ function `(s (s - 1) Λ₀(s) + 1) / 2` has order at most one. -/
def H2 : Prop := ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ z : ℂ,
    ‖(z * (z - 1) * completedRiemannZeta₀ z + 1) / 2‖ ≤ Real.exp (C * (1 + ‖z‖) ^ (1 + ε))

/-- The digamma series: `ψ(z) + γ = ∑ₙ (1/(n+1) - 1/(n+z))` away from the poles. -/
def H3 : Prop := ∀ z : ℂ, (∀ n : ℕ, z ≠ -n) →
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
      (Complex.digamma z + Real.eulerMascheroniConstant)

/-- Analytic core: the Hadamard expansion of ξ and the digamma series give Dudek under RH. -/
def H4 : Prop := ∀ (ι : Type) (ρ : ι → ℂ) (B : ℂ), Countable ι →
    (∀ i, (ρ i * (ρ i - 1) * completedRiemannZeta₀ (ρ i) + 1) / 2 = 0) →
    (∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 = 0 → ∃ i, ρ i = s) →
    Summable (fun i => ‖ρ i‖⁻¹ ^ 2) →
    (∀ s : ℂ, (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2 ≠ 0 →
      logDeriv (fun w : ℂ => (w * (w - 1) * completedRiemannZeta₀ w + 1) / 2) s =
        B + ∑' i, (1 / (s - ρ i) + 1 / ρ i)) →
    (∀ z : ℂ, (∀ n : ℕ, z ≠ -n) →
      HasSum (fun n : ℕ => 1 / ((n : ℂ) + 1) - 1 / ((n : ℂ) + z))
        (Complex.digamma z + Real.eulerMascheroniConstant)) →
    RiemannHypothesis → ∀ x : ℝ, 2 ≤ x →
      ∃ p : ℕ, p.Prime ∧ x - 4 / Real.pi * Real.sqrt x * Real.log x < p ∧ (p : ℝ) ≤ x

theorem main : H1 → H2 → H3 → H4 → OMA.R_Gilbreath_gilbreath_conjecture_R3_H2_R1.H2 := by
  intro h1 h2 h3 h4
  obtain ⟨ι, ρ, B, hc, hz, hall, hs, hl⟩ :=
    h1 (fun s => (s * (s - 1) * completedRiemannZeta₀ s + 1) / 2)
      ((((differentiable_id.mul (differentiable_id.sub_const 1)).mul
        differentiable_completedZeta₀).add_const 1).div_const 2) (by norm_num) h2
  exact h4 ι ρ B hc hz hall hs hl h3

end OMA.R_Gilbreath_gilbreath_conjecture_R3_H2_R1_H2_R1
