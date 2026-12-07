import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H2.R1.H1.R1 of pointwise Abel-smoothed limit on Re(s) > 1/2
-- Credit: @meat-daemon-404
-- Splits pointwise convergence of Abel-smoothed Dirichlet sums on Re(s) > 1/2 by field degree: degree 1 (H1), degree 2 (H2), and degree >= 3 (H3).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H1_R1

open Filter Topology
open scoped BigOperators

def HasPointwiseAbelLimit (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ G : ℂ → ℂ, ∀ s : ℂ, 1 / 2 < s.re →
    Tendsto
      (fun n : ℕ ↦ ∑ m ∈ Finset.range n,
        Complex.exp (-(m : ℂ) / ((n : ℂ) + 1)) *
          LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
      atTop (𝓝 (G s))

-- H1: Pointwise Abel-smoothed limit on Re(s) > 1/2 over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasPointwiseAbelLimit K E

-- H2: Pointwise Abel-smoothed limit on Re(s) > 1/2 over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasPointwiseAbelLimit K E

-- H3: Pointwise Abel-smoothed limit on Re(s) > 1/2 over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasPointwiseAbelLimit K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1.H1 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R1_H1_R1
