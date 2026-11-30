import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1

open Complex Filter Asymptotics Topology UpperHalfPlane ModularForm Matrix MatrixGroups
open Matrix.SpecialLinearGroup Matrix.GeneralLinearGroup
-- Modularity in coefficient form for the non-CM case.
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ∉ ({0, 1728, -3375, 8000, -32768, 54000, 287496, -884736, -12288000, 16581375,
      -884736000, -147197952000, -262537412640768000} : Set ℚ) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

-- Every positive power bounds a cusp form at a rational cusp.
def H2 : Prop := ∀ (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (r : ℚ) (M : ℕ),
    (fun y : ℝ => f (ofComplex (((r : ℝ) : ℂ) + Complex.I * y))) =O[𝓝[>] 0]
      fun t : ℝ => t ^ (M : ℝ)
theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2.H2 := by
  intro hm hdec E _ hj r _ _ M
  obtain ⟨N, hN, f, hc⟩ := hm E hj
  letI : NeZero N := ⟨hN.ne'⟩
  refine (hdec N f r M).congr' ?_ (EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2.qexp_eq N f (fun n => (E.LFunction n : ℂ)) (by simp) hc (r : ℝ) y hy).symm

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R2_H2_R1
