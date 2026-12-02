import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R2.H1.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H1.R2.H2.R2.H1.R2.H1
-- Credit: @LiJiaHua1024

/-! Reduce complex spanning by weight-two cusp forms with rational positive Fourier
coefficients to spanning by forms with integral positive Fourier coefficients, and
split levels of index at least twelve into squarefree and non-squarefree levels. -/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2_H1_R1

open UpperHalfPlane
open scoped MatrixGroups ModularForm

/-- Weight-two cusp forms with integral positive Fourier coefficients span over
the complex numbers at squarefree levels of index at least twelve. -/
def H1 : Prop :=
  ∀ (N : ℕ) [NeZero N],
    Squarefree N →
    12 ≤ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ →
    Submodule.span ℂ {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
      ∀ i : ℕ, ∃ a : ℤ, (qExpansion 1 f).coeff (i + 1) = (a : ℂ)} = ⊤

/-- Weight-two cusp forms with integral positive Fourier coefficients span over
the complex numbers at non-squarefree levels of index at least twelve. -/
def H2 : Prop :=
  ∀ (N : ℕ) [NeZero N],
    ¬ Squarefree N →
    12 ≤ (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).relIndex 𝒮ℒ →
    Submodule.span ℂ {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
      ∀ i : ℕ, ∃ a : ℤ, (qExpansion 1 f).coeff (i + 1) = (a : ℂ)} = ⊤

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2.H1 := by
  intro h1 h2 N _ hidx
  have hZ :
      Submodule.span ℂ {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
        ∀ i : ℕ, ∃ a : ℤ, (qExpansion 1 f).coeff (i + 1) = (a : ℂ)} = ⊤ := by
    by_cases hsq : Squarefree N
    · exact h1 N hsq hidx
    · exact h2 N hsq hidx
  have hsub :
      {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
        ∀ i : ℕ, ∃ a : ℤ, (qExpansion 1 f).coeff (i + 1) = (a : ℂ)} ⊆
      {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
        ∀ i : ℕ, ∃ q : ℚ, (qExpansion 1 f).coeff (i + 1) = (q : ℂ)} := by
    intro f hf i
    obtain ⟨a, ha⟩ := hf i
    exact ⟨(a : ℚ), by simpa only [Rat.cast_intCast] using ha⟩
  have hle :
      (⊤ : Submodule ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2)) ≤
      Submodule.span ℂ {f : CuspForm (CongruenceSubgroup.Gamma0 N) 2 |
        ∀ i : ℕ, ∃ q : ℚ, (qExpansion 1 f).coeff (i + 1) = (q : ℂ)} := by
    rw [← hZ]
    exact Submodule.span_mono hsub
  exact top_unique hle

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R2_H1_R1
