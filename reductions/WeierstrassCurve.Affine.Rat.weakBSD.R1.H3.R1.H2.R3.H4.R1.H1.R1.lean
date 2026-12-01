import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H4.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits the Conrad-Diamond-Taylor exceptional finite set of rational `j`-invariants into two
disjoint Galois-image families whose finite sets combine via `S₁ ∪ S₂`:
- `H1`: reducible 3-torsion and reducible 5-torsion (rational 15-isogeny, modular curve `X_0(15)`).
- `H2`: irreducible 3-torsion with abelian restriction over `ℚ(sqrt(-3))` and reducible 5-torsion.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H1_R1

/-- Finitely many exceptional rational `j`-invariants with both 3- and 5-isogenies and modular representatives. -/
def H1 : Prop :=
  ∃ S : Finset ℚ,
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
      (∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 5 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
      E.«j» ∈ S) ∧
    ∀ j ∈ S, ∃ A : WeierstrassCurve.Affine ℚ, ∃ _ : A.IsElliptic, A.«j» = j ∧
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)

/-- Finitely many exceptional rational `j`-invariants with dihedral mod-3 image and a 5-isogeny, plus modular representatives. -/
def H2 : Prop :=
  ∃ S : Finset ℚ,
    (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
      (¬∃ σ τ : Field.absoluteGaloisGroup ℚ,
        (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
        ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
          E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
            E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
      (∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 5 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
      E.«j» ∈ S) ∧
    ∀ j ∈ S, ∃ A : WeierstrassCurve.Affine ℚ, ∃ _ : A.IsElliptic, A.«j» = j ∧
      ∃ N : ℕ, 0 < N ∧
        ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
          ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (A.LFunction n : ℂ)

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1.H1 := by
  intro h1 h2
  obtain ⟨S₁, hlist₁, hreps₁⟩ := h1
  obtain ⟨S₂, hlist₂, hreps₂⟩ := h2
  refine ⟨S₁ ∪ S₂, ?_, ?_⟩
  · intro E _ hnot3 h5
    rcases Classical.em
      (∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
        ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H)
      with hred3 | hirr3
    · exact Finset.mem_union_left S₂ (hlist₁ E hred3 h5)
    · have hnotab : ¬∃ σ τ : Field.absoluteGaloisGroup ℚ,
          (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
          ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
            E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
              E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x) :=
        fun hab => hnot3 ⟨hirr3, hab⟩
      exact Finset.mem_union_right S₁ (hlist₂ E hirr3 hnotab h5)
  · intro j hj
    rcases Finset.mem_union.«mp» hj with hj₁ | hj₂
    · exact hreps₁ j hj₁
    · exact hreps₂ j hj₂

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H4_R1_H1_R1
