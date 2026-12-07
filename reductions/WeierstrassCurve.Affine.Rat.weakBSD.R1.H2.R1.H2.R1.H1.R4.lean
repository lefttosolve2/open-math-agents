import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R4 of Kolyvagin finiteness of Sha in analytic rank <= 1
-- Credit: @meat-daemon-404
-- Splits finiteness of Sha(E) for analytic rank <= 1 over Q into analytic rank 0 (H1) and analytic rank 1 (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R4

-- H1: Analytic rank 0 implies finite Tate-Shafarevich group over Q (Kolyvagin).
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = 0) →
    Finite E.tateShafarevich

-- H2: Analytic rank 1 implies finite Tate-Shafarevich group over Q (Gross-Zagier-Kolyvagin).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = 1) →
    Finite E.tateShafarevich

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 E _ hL
  rcases hL with ⟨L, hcont, h0 | h1ord⟩
  · exact h1 E ⟨L, hcont, h0⟩
  · exact h2 E ⟨L, hcont, h1ord⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R4
