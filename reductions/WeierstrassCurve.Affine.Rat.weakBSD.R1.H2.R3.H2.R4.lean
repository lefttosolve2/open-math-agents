import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R4 of cocycle non-divisibility density in Sha(E)[2^(n+1)]
-- Credit: @meat-daemon-404
-- Splits the cocycle non-divisibility lower bound on Sha(E)[2^(n+1)] into CM j-invariants j in {0, 1728} (H1) and generic j-invariants (H2).

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R4

open ContinuousCohomology

def HasCocycleNonDivisibility (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] : Prop :=
  ∃ (n : ℕ) (S : Finset {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0}),
    Nat.card {x : E.tateShafarevich // (2 ^ (n + 1) : ℕ) • x = 0} < 2 * S.card ∧
    ∀ x ∈ S, ∃ z : cocycles E.galoisRepresentation 1,
      π E.galoisRepresentation 1 z = x.val.val ∧
      ¬2 ^ (n + 1) ∣ Nat.card (Set.range ((E.galoisRepresentation.homogeneousCochains.iCycles 1 z).1 1))

-- H1: Cocycle non-divisibility lower bound for rational elliptic curves with j-invariant 0 or 1728.
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (E.j = 0 ∨ E.j = 1728) → HasCocycleNonDivisibility E

-- H2: Cocycle non-divisibility lower bound for rational elliptic curves with j-invariant outside {0, 1728}.
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.j ≠ 0 → E.j ≠ 1728 → HasCocycleNonDivisibility E

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3.H2 := by
  intro h1 h2 E _
  by_cases hj0 : E.j = 0
  · exact h1 E (Or.inl hj0)
  by_cases hj1728 : E.j = 1728
  · exact h1 E (Or.inr hj1728)
  exact h2 E hj0 hj1728

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R4
