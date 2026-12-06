import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R3.H2.R2 of finite moment multiplier certificate
-- Credit: @meat-daemon-404
-- Splits the truncated logarithmic moment cancellation certificate by number field degree: degree 1 (Q), degree 2 (quadratic), and degree >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R2

open scoped BigOperators

def HasMomentCertificate (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] : Prop :=
  let f : ℕ → ℂ := fun n ↦ (E.LFunction n : ℂ)
  let u := fun (X k : ℕ) ↦ (-1 : ℂ) ^ k *
    (∑ m ∈ Finset.range X, LSeries.term (LSeries.logMul^[k] f) 2 m) / k.factorial
  ∃ M : ℕ → ℝ, (∀ k, 0 ≤ M k) ∧ (∀ R : ℝ, 0 ≤ R → Summable fun k ↦ M k * R ^ k) ∧
    ∀ N : ℕ, ∃ X ≥ N, ∃ q : Polynomial ℂ, q.coeff 0 = 1 ∧ ∀ k ≤ N,
      ‖q.coeff k‖ ≤ M k ∧ ‖∑ j ∈ Finset.range (k + 1), q.coeff j * u X (k - j)‖ ≤ M k

-- H1: Finite moment multiplier certificate for number fields of degree 1 (isomorphic to Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasMomentCertificate K E

-- H2: Finite moment multiplier certificate for quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasMomentCertificate K E

-- H3: Finite moment multiplier certificate for number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasMomentCertificate K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R3_H2_R2
