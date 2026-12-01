import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R3.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R3.H1
-- Credit: @LiJiaHua1024
--
-- Classical 2-descent decomposition of 2-descent finiteness over ℚ:
-- H1: 2-isogeny descent regime — elliptic curves over ℚ with a nontrivial rational 2-torsion point
--     have finite E(ℚ) / 2E(ℚ) and finite Ш(E)[2].
-- H2: General 2-descent weak Mordell-Weil — elliptic curves over ℚ without nontrivial rational
--     2-torsion have finite E(ℚ) / 2E(ℚ).
-- H3: General 2-descent Tate-Shafarevich 2-torsion finiteness — elliptic curves over ℚ without
--     nontrivial rational 2-torsion have finite Ш(E)[2].

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H1_R1

def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range) ∧
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Finite (E.Point ⧸ (nsmulAddMonoidHom (2 : ℕ) : E.Point →+ E.Point).range)

def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬ ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    Finite {x : E.tateShafarevich // (2 : ℕ) • x = 0}

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3.H1 := by
  intro h1 h2 h3 E _
  classical
  by_cases ht : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
  · exact h1 E ht
  · exact ⟨h2 E ht, h3 E ht⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R3_H1_R1
