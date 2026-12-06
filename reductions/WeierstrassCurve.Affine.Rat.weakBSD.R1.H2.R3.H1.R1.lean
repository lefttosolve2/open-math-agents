import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H1.R1 of bounded cocycle representation of Sha(E)[2]
-- Credit: @meat-daemon-404
-- Splits the continuous finite-image cocycle bound for Sha(E)[2] into CM j-invariants j in {0, 1728} (H1) and generic j-invariants (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H1_R1

open ContinuousCohomology

def HasBoundedTwoTorsionCocycles (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ (b : ℕ) (c : Field.absoluteGaloisGroup ℚ → Fin b) (T : Finset E.galoisRepresentation),
    Continuous c ∧ (∀ a ∈ T, (2 : ℕ) • a = 0) ∧
    ∀ (x : E.tateShafarevich), (2 : ℕ) • x = 0 →
      ∃ (f : Fin b → T) (z : cocycles E.galoisRepresentation 1),
        π E.galoisRepresentation 1 z = x.val ∧
        ∀ g, (E.galoisRepresentation.homogeneousCochains.iCycles 1 z).1 1 g = (f (c g)).val

-- H1: Bounded cocycle representation of Sha(E)[2] for rational elliptic curves with j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → HasBoundedTwoTorsionCocycles E

-- H2: Bounded cocycle representation of Sha(E)[2] for rational elliptic curves with j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → HasBoundedTwoTorsionCocycles E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.H1 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H1_R1
