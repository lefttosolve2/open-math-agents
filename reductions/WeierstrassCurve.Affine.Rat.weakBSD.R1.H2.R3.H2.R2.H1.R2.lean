import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R2.H1.R2 of bounded finite 2-primary Sha over Q
-- Credit: @meat-daemon-404
-- Splits finite bounded 2-primary Tate-Shafarevich group over Q into CM j in {0, 1728} (H1) and generic j (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R2

-- H1: Finite bounded 2-primary Sha over Q for j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) →
    ∃ e : ℕ, Finite {x : E.tateShafarevich // (2 ^ e : ℕ) • x = 0} ∧
      ∀ (x : E.tateShafarevich) (m : ℕ), (2 ^ m : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

-- H2: Finite bounded 2-primary Sha over Q for generic j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 →
    ∃ e : ℕ, Finite {x : E.tateShafarevich // (2 ^ e : ℕ) • x = 0} ∧
      ∀ (x : E.tateShafarevich) (m : ℕ), (2 ^ m : ℕ) • x = 0 → (2 ^ e : ℕ) • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2.H1 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R2_H1_R2
