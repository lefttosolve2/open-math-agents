import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R4.H3.R3.H2.R1 stratified by number field degree
-- Credit: @meat-daemon-404
-- Splits by number field degree: degree 1 (Q, H1), degree 2 (quadratic, H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H2_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane WeierstrassCurve
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 →
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    (¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ)) →
    ∀ p : Polynomial ℂ, p.eval 1 ≠ 0 →
    (∃ t : ℝ, 1 < t ∧ Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      iteratedDeriv n (fun z => p.eval z * E.LSeries z) 2 * (t : ℂ)^n)) →
    let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
    let u (k X : ℕ) := (-1 : ℂ)^k *
      ∑ d ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] a) 2 d
    let b (k X : ℕ) := ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * iteratedDeriv i (fun z => p.eval z) 2 * u (k-i) X
    ∃ j ≤ Module.finrank ℤ E.Point, ∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ N : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
        ε ≤ ‖∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * b (n+j) X * (-1 : ℂ)^n‖

-- H2: Quadratic number fields (degree 2).
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    (¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ)) →
    ∀ p : Polynomial ℂ, p.eval 1 ≠ 0 →
    (∃ t : ℝ, 1 < t ∧ Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      iteratedDeriv n (fun z => p.eval z * E.LSeries z) 2 * (t : ℂ)^n)) →
    let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
    let u (k X : ℕ) := (-1 : ℂ)^k *
      ∑ d ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] a) 2 d
    let b (k X : ℕ) := ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * iteratedDeriv i (fun z => p.eval z) 2 * u (k-i) X
    ∃ j ≤ Module.finrank ℤ E.Point, ∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ N : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
        ε ≤ ‖∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * b (n+j) X * (-1 : ℂ)^n‖

-- H3: Number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    (∃ L, HasseWeil.HasMeromorphicContinuation E L) →
    (¬ E.LSeries =ᶠ[𝓝 2] (0 : ℂ → ℂ)) →
    ∀ p : Polynomial ℂ, p.eval 1 ≠ 0 →
    (∃ t : ℝ, 1 < t ∧ Summable (fun n : ℕ => (n.factorial : ℂ)⁻¹ *
      iteratedDeriv n (fun z => p.eval z * E.LSeries z) 2 * (t : ℂ)^n)) →
    let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
    let u (k X : ℕ) := (-1 : ℂ)^k *
      ∑ d ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] a) 2 d
    let b (k X : ℕ) := ∑ i ∈ Finset.range (k+1),
      (k.choose i : ℂ) * iteratedDeriv i (fun z => p.eval z) 2 * u (k-i) X
    ∃ j ≤ Module.finrank ℤ E.Point, ∃ ε : ℝ, 0 < ε ∧
      ∃ᶠ N : ℕ in atTop, ∃ᶠ X : ℕ in atTop,
        ε ≤ ‖∑ n ∈ Finset.range N, (n.factorial : ℂ)⁻¹ * b (n+j) X * (-1 : ℂ)^n‖

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R4_H3_R3_H2_R1
