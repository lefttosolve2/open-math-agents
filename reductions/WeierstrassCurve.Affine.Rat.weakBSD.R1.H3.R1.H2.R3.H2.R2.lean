import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H2
-- Credit: @LiJiaHua1024

/-!
Splits modularity lifting at `p ∈ {3, 5}` into three distinct arithmetic regimes:
- `H1`: 3-adic modularity lifting for elliptic curves `E` over `ℚ` that are good at 3
  and have integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good reduction).
- `H2`: 3-adic modularity lifting for elliptic curves `E` over `ℚ` that are good at 3
  and have non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative at some prime).
- `H3`: 5-adic modularity lifting for elliptic curves `E` over `ℚ` with irreducible `E[5]`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R2

/-- 3-adic modularity lifting for curves good at 3 with integral `j`-invariant (`E.«j».den = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ σ τ : Field.absoluteGaloisGroup ℚ,
      (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
      ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
        E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
          E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    E.«j».den = 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- 3-adic modularity lifting for curves good at 3 with non-integral `j`-invariant (`E.«j».den ≠ 1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ σ τ : Field.absoluteGaloisGroup ℚ,
      (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w ∧ τ.«toAlgHom» w = w) ∧
      ∃ x : E.galoisRepresentation.V, 3 • x = 0 ∧
        E.galoisRepresentation.ρ σ (E.galoisRepresentation.ρ τ x) ≠
          E.galoisRepresentation.ρ τ (E.galoisRepresentation.ρ σ x)) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    E.«j».den ≠ 1 →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- 5-adic modularity lifting for elliptic curves `E` over `ℚ` with irreducible `E[5]`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 5 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((5 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3.H2 := by
  intro h3good h3mult h5 E _ p hp hirr htw hmod
  classical
  rcases hp with rfl | rfl
  · by_cases hj : E.«j».den = 1
    · exact h3good E hirr (htw rfl) hmod hj
    · exact h3mult E hirr (htw rfl) hmod hj
  · exact h5 E hirr hmod

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R2
