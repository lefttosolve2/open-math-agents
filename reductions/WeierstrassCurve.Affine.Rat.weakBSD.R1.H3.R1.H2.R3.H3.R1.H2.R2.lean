import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits mod-5 L-function congruence from isomorphic residual 5-torsion Galois representations
into three disjoint reduction regimes by j-invariant integrality of `E` and `E'`:
- `H1`: both `E` and `E'` have integral j-invariant (everywhere potentially good reduction).
- `H2`: `E` has integral j-invariant while `E'` has non-integral j-invariant.
- `H3`: `E` has non-integral j-invariant (potentially multiplicative reduction at some prime).
-/

open scoped Classical

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H2_R2

/-- Mod-5 L-function congruence when both `E` and `E'` have integral j-invariant. -/
def H1 : Prop :=
  ∀ (E E' : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [E'.IsElliptic],
    E.«j».den = 1 → E'.«j».den = 1 →
    (∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker» ≃+
        (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).«ker»,
      ∀ (σ : Field.absoluteGaloisGroup ℚ)
        (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker»),
        (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
        (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)) →
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, n.Coprime M → (5 : ℤ) ∣ E'.LFunction n - E.LFunction n

/-- Mod-5 L-function congruence when `E` has integral j-invariant and `E'` has non-integral j-invariant. -/
def H2 : Prop :=
  ∀ (E E' : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [E'.IsElliptic],
    E.«j».den = 1 → E'.«j».den ≠ 1 →
    (∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker» ≃+
        (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).«ker»,
      ∀ (σ : Field.absoluteGaloisGroup ℚ)
        (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker»),
        (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
        (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)) →
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, n.Coprime M → (5 : ℤ) ∣ E'.LFunction n - E.LFunction n

/-- Mod-5 L-function congruence when `E` has non-integral j-invariant. -/
def H3 : Prop :=
  ∀ (E E' : WeierstrassCurve.Affine ℚ) [E.IsElliptic] [E'.IsElliptic],
    E.«j».den ≠ 1 →
    (∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker» ≃+
        (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).«ker»,
      ∀ (σ : Field.absoluteGaloisGroup ℚ)
        (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker»),
        (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
        (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)) →
    ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, n.Coprime M → (5 : ℤ) ∣ E'.LFunction n - E.LFunction n

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1.H2 := by
  intro h1 h2 h3 E E' _ _ he
  by_cases hj : E.«j».den = 1
  · by_cases hj' : E'.«j».den = 1
    · exact h1 E E' hj hj' he
    · exact h2 E E' hj hj' he
  · exact h3 E E' hj he

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H2_R2
