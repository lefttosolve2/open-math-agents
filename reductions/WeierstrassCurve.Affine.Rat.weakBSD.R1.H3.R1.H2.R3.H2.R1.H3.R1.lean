import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H2.R1.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H2.R1.H3
-- Credit: @LiJiaHua1024

/-!
Splits the `p = 3` and `p = 5` modularity lifting theorem into three disjoint regimes,
unwrapping the Taylor-Wiles non-invariant-line condition at `p = 3` and dropping it at `p = 5`:
- `H1`: `p = 3` modularity lift with integral `j`-invariant (`E.«j».den = 1`).
- `H2`: `p = 3` modularity lift with non-integral `j`-invariant (`E.«j».den ≠ 1`).
- `H3`: `p = 5` modularity lift without the vacuous `p = 3` Taylor-Wiles guard.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1_H3_R1

open Matrix

/-- Modularity lifting at `p = 3` for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ e : (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker ≃+
        (Fin 2 → ZMod 3),
      ∃ R : Field.absoluteGaloisGroup ℚ → Matrix (Fin 2) (Fin 2) (ZMod 3),
        (∀ (σ : Field.absoluteGaloisGroup ℚ)
            (x : (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker)
            (hx : E.galoisRepresentation.ρ σ x ∈
              (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker),
          e ⟨E.galoisRepresentation.ρ σ x, hx⟩ = R σ *ᵥ e x) ∧
        ∀ L : Submodule (AlgebraicClosure (ZMod 3)) (Fin 2 → AlgebraicClosure (ZMod 3)),
          Module.finrank (AlgebraicClosure (ZMod 3)) L = 1 →
          ∃ σ, (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w) ∧
            ∃ v ∈ L, (R σ).«map» (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) *ᵥ v ∉ L) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧
      (∀ l n : ℕ, l.Prime → 1 ≤ n →
        a (l * n) + (if l ∣ N ∨ ¬l ∣ n then 0 else (l : ℂ) * a (n / l)) = a l * a n) ∧
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧
      ∃ c : ℕ → integralClosure ℤ ℂ,
        (∀ n : ℕ, 1 ≤ n → (c n : ℂ) = a n) ∧
        ∀ n : ℕ, 1 ≤ n → n.Coprime M → c n - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity lifting at `p = 3` for curves with non-integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ e : (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker ≃+
        (Fin 2 → ZMod 3),
      ∃ R : Field.absoluteGaloisGroup ℚ → Matrix (Fin 2) (Fin 2) (ZMod 3),
        (∀ (σ : Field.absoluteGaloisGroup ℚ)
            (x : (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker)
            (hx : E.galoisRepresentation.ρ σ x ∈
              (nsmulAddMonoidHom 3 : E.galoisRepresentation.V →+ E.galoisRepresentation.V).ker),
          e ⟨E.galoisRepresentation.ρ σ x, hx⟩ = R σ *ᵥ e x) ∧
        ∀ L : Submodule (AlgebraicClosure (ZMod 3)) (Fin 2 → AlgebraicClosure (ZMod 3)),
          Module.finrank (AlgebraicClosure (ZMod 3)) L = 1 →
          ∃ σ, (∀ w : AlgebraicClosure ℚ, w ^ 2 = -3 → σ.«toAlgHom» w = w) ∧
            ∃ v ∈ L, (R σ).«map» (algebraMap (ZMod 3) (AlgebraicClosure (ZMod 3))) *ᵥ v ∉ L) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧
      (∀ l n : ℕ, l.Prime → 1 ≤ n →
        a (l * n) + (if l ∣ N ∨ ¬l ∣ n then 0 else (l : ℂ) * a (n / l)) = a l * a n) ∧
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧
      ∃ c : ℕ → integralClosure ℤ ℂ,
        (∀ n : ℕ, 1 ≤ n → (c n : ℂ) = a n) ∧
        ∀ n : ℕ, 1 ≤ n → n.Coprime M → c n - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

/-- Modularity lifting at `p = 5`. -/
def H3 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 5 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧
      (∀ l n : ℕ, l.Prime → 1 ≤ n →
        a (l * n) + (if l ∣ N ∨ ¬l ∣ n then 0 else (l : ℂ) * a (n / l)) = a l * a n) ∧
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((5 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧
      ∃ c : ℕ → integralClosure ℤ ℂ,
        (∀ n : ℕ, 1 ≤ n → (c n : ℂ) = a n) ∧
        ∀ n : ℕ, 1 ≤ n → n.Coprime M → c n - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        ∀ n : ℕ, 1 ≤ n → (UpperHalfPlane.qExpansion 1 f).coeff n = (E.LFunction n : ℂ)

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1.H3 := by
  intro h1 h2 h3 E _ p hp hirr htw heig
  classical
  rcases hp with rfl | rfl
  · by_cases hj : E.«j».den = 1
    · exact h1 E hj hirr (htw rfl) heig
    · exact h2 E hj hirr (htw rfl) heig
  · exact h3 E hirr heig

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1_H3_R1
