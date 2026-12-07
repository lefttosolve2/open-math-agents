import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R1.H2.R2.H2.R1 of weighted exponential asymptotic near 0+
-- Credit: @meat-daemon-404
-- Splits the weighted exponential series O(t^(r-m)) bound near 0+ by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2_H2_R1

open Filter Topology Asymptotics

def HasWeightedExpAsymptotic (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∀ r : ℕ, ∃ m : ℕ, r ≤ m ∧
    (fun t : ℝ ↦ ∑' n : ℕ, (E.LFunction n : ℂ) * (n : ℂ) ^ m * (Real.exp (-(n : ℝ) * t) : ℂ))
      =O[𝓝[>] 0] (fun t ↦ t ^ ((r : ℝ) - (m : ℝ)))

-- H1: Weighted exponential asymptotic near 0+ over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasWeightedExpAsymptotic K E

-- H2: Weighted exponential asymptotic near 0+ over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasWeightedExpAsymptotic K E

-- H3: Weighted exponential asymptotic near 0+ over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasWeightedExpAsymptotic K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R1_H2_R2_H2_R1
