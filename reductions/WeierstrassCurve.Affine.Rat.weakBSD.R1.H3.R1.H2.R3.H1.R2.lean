import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H1
-- Credit: @LiJiaHua1024

/-!
Splits mod-3 residual modularity for elliptic curves `E / ℚ` with irreducible
3-torsion representation `E[3]` into three disjoint arithmetic regimes by
integrality of `E.«j»` and existence of a nontrivial rational 2-torsion point:
- `H1`: integral `j`-invariant (`E.«j».den = 1`) with a rational 2-torsion point.
- `H2`: integral `j`-invariant (`E.«j».den = 1`) without a rational 2-torsion point.
- `H3`: non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative reduction).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R2

/-- Mod-3 residual modularity for curves with irreducible `E[3]`, integral `j`-invariant, and rational 2-torsion. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    E.«j».den = 1 →
    (∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P

/-- Mod-3 residual modularity for curves with irreducible `E[3]`, integral `j`-invariant, and trivial rational 2-torsion. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    E.«j».den = 1 →
    (¬∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P

/-- Mod-3 residual modularity for curves with irreducible `E[3]` and non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    E.«j».den ≠ 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H1 := by
  classical
  intro h1 h2 h3 E _ hirr
  by_cases hj : E.«j».den = 1
  · by_cases h2t : ∃ P : E.Point, P ≠ 0 ∧ (2 : ℕ) • P = 0
    · exact h1 E hirr hj h2t
    · exact h2 E hirr hj h2t
  · exact h3 E hirr hj

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H1_R2
