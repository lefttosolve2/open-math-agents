import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H1.R1 of 2-Selmer finiteness pair over Q
-- Credit: @meat-daemon-404
-- Decouples the 2-Selmer finiteness conjunction into Weak Mordell-Weil E(Q)/2E(Q) (H1) and finiteness of 2-torsion in Sha(E)[2] (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H1_R1

-- H1: Weak Mordell-Weil theorem over Q: E(Q) / 2 E(Q) is finite.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range)

-- H2: Finiteness of the 2-torsion subgroup of the Tate-Shafarevich group Sha(E)[2].
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4.H1 := by
  intro h1 h2 E _
  exact ⟨h1 E, h2 E⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H1_R1
