import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H3.R2.H3.R4 of 2^a = |E(Q)/U| * |V| central order comparison
-- Credit: @meat-daemon-404
-- Splits the central Taylor order comparison 2^a = |E(Q)/U| * |V| over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R4

def HasCentralOrderMatch (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) : Prop :=
  let U := (nsmulAddMonoidHom (α := E.Point) 2).range ⊔
    ⨆ n : ℕ, (nsmulAddMonoidHom (α := E.Point) (2 ^ n)).ker
  let V := (nsmulAddMonoidHom (α := E.tateShafarevich) 2).ker ⊓
    ⨅ n : ℕ, (nsmulAddMonoidHom (α := E.tateShafarevich) (2 ^ n)).range
  ∃ a : ℕ, (∀ j < a, iteratedDeriv j (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 = 0) ∧
    iteratedDeriv a (ModularForm.L (two_pos : (0 : ℤ) < 2) f) 1 ≠ 0 ∧
    2 ^ a = Nat.card (E.Point ⧸ U) * Nat.card V

-- H1: Central order comparison 2^a = |E(Q)/U| * |V| for CM curves j in {0, 1728}.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    (E.j = 0 ∨ E.j = 1728) →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    HasCentralOrderMatch E N f

-- H2: Central order comparison 2^a = |E(Q)/U| * |V| for generic j outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (N : ℕ) [NeZero N]
    (f : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2),
    E.j ≠ 0 → E.j ≠ 1728 →
    (∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)) →
    HasCentralOrderMatch E N f

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2.H3 := by
  intro h1 h2 E _ N _ f hq
  by_cases hj0 : E.j = 0
  · exact h1 E N f (Or.inl hj0) hq
  by_cases hj1728 : E.j = 1728
  · exact h1 E N f (Or.inr hj1728) hq
  exact h2 E N f hj0 hj1728 hq

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H3_R2_H3_R4
