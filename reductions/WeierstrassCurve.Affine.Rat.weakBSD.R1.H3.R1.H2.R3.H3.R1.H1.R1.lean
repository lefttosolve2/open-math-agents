import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H3.R1.H1
-- Credit: @LiJiaHua1024

/-!
Discharges the non-dihedral irreducible mod-3 branch of Wiles's 3-5 switch directly via
`E' = E` and `AddEquiv.refl`, reducing the remaining obstructions to two disjoint cases:
- `H1`: reducible mod-3 Galois representation (existence of a Galois-invariant subgroup of
  order 3 in `E.galoisRepresentation.V`).
- `H2`: irreducible mod-3 Galois representation whose restriction to `ℚ(√-3)` has abelian
  image on `E[3]` (the dihedral obstruction).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R1

open scoped Classical

/-- Wiles 3-5 switch when `E / ℚ` has a Galois-invariant subgroup of order 3 (reducible mod-3 case). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker» ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).«ker», ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker»),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)

/-- Wiles 3-5 switch when `E[3]` is irreducible over `ℚ` but abelian over `ℚ(√-3)` (dihedral mod-3 case). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (¬∃ σ τ : Field.absoluteGaloisGroup ℚ,
      (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
      ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
        E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
          E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
    ∃ E' : WeierstrassCurve.Affine ℚ, ∃ _ : E'.IsElliptic,
      ((¬∃ H : AddSubgroup E'.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E'.galoisRepresentation.ρ σ x ∈ H) ∧
      ∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
        ∃ x : E'.galoisRepresentation.V, 3 • x = 0 ∧
          E'.galoisRepresentation.ρ σ (E'.galoisRepresentation.ρ τ x) ≠
            E'.galoisRepresentation.ρ τ (E'.galoisRepresentation.ρ σ x)) ∧
      ∃ e : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker» ≃+ (nsmulAddMonoidHom (α := E'.galoisRepresentation.V) 5).«ker», ∀ (σ : Field.absoluteGaloisGroup ℚ) (x y : (nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker»),
      (y : E.galoisRepresentation.V) = E.galoisRepresentation.ρ σ x →
      (e y : E'.galoisRepresentation.V) = E'.galoisRepresentation.ρ σ (e x)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1.H1 := by
  intro h1 h2 E hE
  classical
  by_cases hred :
      ∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H
  · exact h1 E hred
  · by_cases hnonab :
        ∃ σ τ : Field.absoluteGaloisGroup ℚ,
          (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
          ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
            E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
              E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)
    · exact ⟨E, hE, ⟨hred, hnonab⟩,
        AddEquiv.refl ((nsmulAddMonoidHom (α := E.galoisRepresentation.V) 5).«ker»),
        fun _ _ _ h ↦ h⟩
    · exact h2 E hred hnonab

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H3_R1_H1_R1
