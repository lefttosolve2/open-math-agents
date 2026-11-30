import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R3.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R3.H2
-- Credit: @LiJiaHua1024

/-! Split the finite-cutoff reflected logarithmic Dirichlet moment test over an
arbitrary number field `K` by the archimedean signature and potential-automorphy
regime of `K`:
H1: totally real number fields (where Hilbert modularity and Taylor potential
    automorphy govern the completed L-function reflection and central parity);
H2: CM number fields (where the 10-author CM potential automorphy theorem
    governs analytic continuation and the functional equation);
H3: mixed-signature non-CM number fields (the remaining open frontier outside
    both totally real and CM potential automorphy). -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3_H2_R1

open Filter NumberField

/-- Finite-cutoff reflected logarithmic moment test over totally real number fields. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsTotallyReal K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let b : ℕ → ℂ := (↑) ∘ E.LFunction
    LSeries.abscissaOfAbsConv b < (2 : ℂ).«re» →
    ∃ (a : ℝ) (p : Fin 2),
    let g := fun s : ℂ => Complex.exp ((a:ℂ)/2*(s-1)) * Complex.Gammaℂ s ^ Module.finrank ℚ K
    let A := fun (q N : ℕ) => ∑ i ∈ Finset.range (q+1),
      (q.choose i : ℂ) * iteratedDeriv i g 2 * ((-1 : ℂ)^(q-i) *
        ∑ n ∈ Finset.range N, LSeries.term (LSeries.«logMul»^[q-i] b) 2 n)
    ∀ j : ℕ, j%2 ≠ p.val → ∀ e : ℝ, 0 < e →
      ∃ᶠ M in atTop, ∀ᶠ N in atTop, ‖∑ k ∈ Finset.range M,
        (k.factorial:ℂ)⁻¹ * ((-1:ℂ)^k * A (k+j) N)‖ ≤ e

/-- Finite-cutoff reflected logarithmic moment test over CM number fields. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] [IsCMField K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    let b : ℕ → ℂ := (↑) ∘ E.LFunction
    LSeries.abscissaOfAbsConv b < (2 : ℂ).«re» →
    ∃ (a : ℝ) (p : Fin 2),
    let g := fun s : ℂ => Complex.exp ((a:ℂ)/2*(s-1)) * Complex.Gammaℂ s ^ Module.finrank ℚ K
    let A := fun (q N : ℕ) => ∑ i ∈ Finset.range (q+1),
      (q.choose i : ℂ) * iteratedDeriv i g 2 * ((-1 : ℂ)^(q-i) *
        ∑ n ∈ Finset.range N, LSeries.term (LSeries.«logMul»^[q-i] b) 2 n)
    ∀ j : ℕ, j%2 ≠ p.val → ∀ e : ℝ, 0 < e →
      ∃ᶠ M in atTop, ∀ᶠ N in atTop, ‖∑ k ∈ Finset.range M,
        (k.factorial:ℂ)⁻¹ * ((-1:ℂ)^k * A (k+j) N)‖ ≤ e

/-- Finite-cutoff reflected logarithmic moment test over mixed-signature non-CM number fields. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ¬ IsTotallyReal K → ¬ IsCMField K →
    let b : ℕ → ℂ := (↑) ∘ E.LFunction
    LSeries.abscissaOfAbsConv b < (2 : ℂ).«re» →
    ∃ (a : ℝ) (p : Fin 2),
    let g := fun s : ℂ => Complex.exp ((a:ℂ)/2*(s-1)) * Complex.Gammaℂ s ^ Module.finrank ℚ K
    let A := fun (q N : ℕ) => ∑ i ∈ Finset.range (q+1),
      (q.choose i : ℂ) * iteratedDeriv i g 2 * ((-1 : ℂ)^(q-i) *
        ∑ n ∈ Finset.range N, LSeries.term (LSeries.«logMul»^[q-i] b) 2 n)
    ∀ j : ℕ, j%2 ≠ p.val → ∀ e : ℝ, 0 < e →
      ∃ᶠ M in atTop, ∀ᶠ N in atTop, ‖∑ k ∈ Finset.range M,
        (k.factorial:ℂ)⁻¹ * ((-1:ℂ)^k * A (k+j) N)‖ ≤ e

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3.H2 := by
  intro hreal hcm hmixed K _ _ _ E _ hb
  classical
  by_cases hr : IsTotallyReal K
  · let := hr
    exact hreal K E hb
  · by_cases hc : IsCMField K
    · let := hc
      exact hcm K E hb
    · exact hmixed K E hr hc hb

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R3_H2_R1
