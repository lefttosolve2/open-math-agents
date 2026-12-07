import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R2.H1.R1 of rational q-expansion basis for S_2(Gamma_0(N))
-- Credit: @meat-daemon-404
-- Splits existence of a rational q-expansion spanning set for S_2(Gamma_0(N)) into prime levels N (H1) and non-prime levels (H2).

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2_H1_R1

open Complex Filter MeasureTheory Set Asymptotics NumberField IsDedekindDomain UpperHalfPlane
open scoped Topology BigOperators FourierTransform NumberField MatrixGroups

-- H1: Rational q-expansion spanning set for S_2(Gamma_0(N)) at prime levels N.
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N], N.Prime →
    12 ≤ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ →
  Submodule.span ℂ {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
    ∀ i : ℕ, ∃ q : ℚ, (qExpansion 1 f).coeff (i+1) = (q : ℂ)} = ⊤

-- H2: Rational q-expansion spanning set for S_2(Gamma_0(N)) at non-prime levels N.
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N], ¬ N.Prime →
    12 ≤ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ →
  Submodule.span ℂ {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
    ∀ i : ℕ, ∃ q : ℚ, (qExpansion 1 f).coeff (i+1) = (q : ℂ)} = ⊤

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2.H1 := by
  intro h1 h2 N _
  by_cases hp : N.Prime
  · exact h1 N hp
  exact h2 N hp

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2_H1_R1
