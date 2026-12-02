import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H2.R3 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R1.H2.R1.H2.R2.H2
-- Credit: @LiJiaHua1024

/-! Split time-domain theta reflection over number fields of degree at least 2
into quadratic number fields (where the integral kernel collapses to the
1-dimensional Bessel K0 integral) and number fields of degree at least 3. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R3

open MeasureTheory
open scoped BigOperators

/-- Time-domain theta reflection over quadratic number fields, with the
collapsed 1-dimensional Bessel K0 integral kernel. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 →
    let W := fun t : ℝ ↦ ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℝ, g c (-t) = ε * g c t

/-- Time-domain theta reflection over number fields of degree at least 3. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K →
    let d := Module.finrank ℚ K
    let W := fun t : ℝ ↦ ∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))
    let g := fun (c : ℝ) (t : ℝ) ↦ (Real.«exp» t : ℂ) *
      ∑' n : ℕ, (E.LFunction n : ℂ) * (W (c * n * Real.«exp» t) : ℂ)
    ∃ c : ℝ, 0 < c ∧ ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      ∀ t : ℝ, g c (-t) = ε * g c t

private lemma kernel_degree_two {d : ℕ} (hd : d = 2) (t : ℝ) :
    (∫ u : Fin (d - 1) → ℝ,
      Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))) =
    ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y)) := by
  subst hd
  change (∫ u : Fin 1 → ℝ,
    Real.«exp» (-(t * Real.«exp» (-(∑ i, u i)) + ∑ i, Real.«exp» (u i)))) =
    ∫ y : ℝ, Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y))
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).«integral_comp'»
    (fun y : ℝ ↦ Real.«exp» (-(t * Real.«exp» (-y) + Real.«exp» y)))
  refine Eq.trans ?_ hmp
  congr 1
  ext u
  simp only [Fin.«sum_univ_one»]
  rfl

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 K _ _ _ E _ hd2
  dsimp only
  rcases Nat.«lt_or_eq_of_le» hd2 with hd3 | hd2'
  · exact h2 K E hd3
  · have hd2'' : Module.finrank ℚ K = 2 := Eq.symm hd2'
    obtain ⟨c, hc, ε, hε, hrefl⟩ := h1 K E hd2''
    refine ⟨c, hc, ε, hε, fun t ↦ ?_⟩
    simp only [kernel_degree_two hd2'']
    exact hrefl t

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R1_H2_R1_H2_R2_H2_R3
