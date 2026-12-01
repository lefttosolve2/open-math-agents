import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1
import Mathlib

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R3.H3.R2.H3.R1.H1.R1.H2: a finite abelian group has ℤ-rank 0.
-- Credit: @gvisniuc

/-!
Every element `x` of a finite abelian group `A` satisfies `(Nat.card A) • x = 0` and
`Nat.card A ≠ 0`. Thus `A` is a torsion `ℤ`-module and its rank is zero.
-/

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R2_H3_R1_H1_R1.H2 := by
  intro A _ _
  rw [rank_eq_zero_iff]
  intro x
  refine ⟨(Nat.card A : ℤ), by exact_mod_cast Nat.card_pos.ne', ?_⟩
  rw [natCast_zsmul]
  exact card_nsmul_eq_zero'
