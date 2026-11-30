import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2
import Mathlib


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H2_R1

-- exact-bsd:Theorem 2.3
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    ModularForm.L (two_pos : (0 : ℤ) < 2) f 1 = 0 →
    deriv (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 →
    Module.finrank ℤ E.Point = 1 ∧ Finite E.tateShafarevich

-- standard: Mordell–Weil theorem
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], Module.Finite ℤ E.Point

-- standard: structure theorem for finitely generated abelian groups
def H3 : Prop :=
  ∀ (A B : Type) [AddCommGroup A] [AddCommGroup B] [Module.Finite ℤ A] [Finite B],
    let U := (nsmulAddMonoidHom (α := A) 2).range ⊔ ⨆ n : ℕ, (nsmulAddMonoidHom (α := A) (2^n)).ker
    let V := (nsmulAddMonoidHom (α := B) 2).ker ⊓ ⨅ n : ℕ, (nsmulAddMonoidHom (α := B) (2^n)).range
    Nat.card (A ⧸ U) * Nat.card V = 2 ^ Module.finrank ℤ A

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2.H2 := by
  intro hkol hmw hcount E _ N _ f hc
  dsimp only
  intro ha hb
  obtain ⟨hr,hfin⟩ := hkol E N f hc ha hb
  letI := hmw E
  letI := hfin
  have h := hcount E.Point E.tateShafarevich
  rw [hr] at h
  simpa using h

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R2_H2_R1
