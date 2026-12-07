import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H1.R3.H2.R2 of Abel-smoothed Dirichlet convergence on Re(s) > 1/2
-- Credit: @meat-daemon-404
-- Splits locally uniform convergence of Abel-smoothed Dirichlet partial sums by number field degree: degree 1 (Q), degree 2 (quadratic), and degree >= 3.

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R2

open scoped BigOperators

def HasAbelSmoothedLimit (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) : Prop :=
  ∃ G : ℂ → ℂ,
    TendstoLocallyUniformlyOn
      (fun n : ℕ ↦ fun s : ℂ ↦ ∑ m ∈ Finset.range n,
        Complex.exp (-(m : ℂ) / ((n : ℂ) + 1)) *
          LSeries.term (fun k : ℕ ↦ (E.LFunction k : ℂ)) s m)
      G Filter.atTop {s : ℂ | 1 / 2 < s.re}

-- H1: Locally uniform Abel-smoothed Dirichlet limit over degree-1 number fields (Q).
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 1 → HasAbelSmoothedLimit K E

-- H2: Locally uniform Abel-smoothed Dirichlet limit over quadratic number fields.
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    Module.finrank ℚ K = 2 → HasAbelSmoothedLimit K E

-- H3: Locally uniform Abel-smoothed Dirichlet limit over number fields of degree >= 3.
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    3 ≤ Module.finrank ℚ K → HasAbelSmoothedLimit K E

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3.H2 := by
  intro h1 h2 h3 K _ _ _ E _
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  by_cases hd1 : Module.finrank ℚ K = 1
  · exact h1 K E hd1
  by_cases hd2 : Module.finrank ℚ K = 2
  · exact h2 K E hd2
  exact h3 K E (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H1_R3_H2_R2
