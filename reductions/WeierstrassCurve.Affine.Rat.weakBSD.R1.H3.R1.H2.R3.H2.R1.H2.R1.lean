import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R3.H2.R1.H2
-- Credit: @LiJiaHua1024

/-!
Splits Deligne-Serre residual eigenform extraction for `p = 3` and `p = 5` into three
disjoint regimes by prime `p` and integrality of `E.«j»`:
- `H1`: `p = 3` with integral `j`-invariant (`E.«j».den = 1`, everywhere potentially good
  reduction).
- `H2`: `p = 3` with non-integral `j`-invariant (`E.«j».den ≠ 1`, potentially multiplicative
  reduction at some finite prime).
- `H3`: `p = 5` residual eigenform extraction.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1_H2_R1

/-- Residual eigenform extraction at `p = 3` for curves with integral `j`-invariant. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den = 1 →
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧
      (∀ l n : ℕ, l.Prime → 1 ≤ n →
        a (l * n) + (if l ∣ N ∨ ¬l ∣ n then 0 else (l : ℂ) * a (n / l)) = a l * a n) ∧
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧
      ∃ c : ℕ → integralClosure ℤ ℂ,
        (∀ n : ℕ, 1 ≤ n → (c n : ℂ) = a n) ∧
        ∀ n : ℕ, 1 ≤ n → n.Coprime M → c n - (E.LFunction n : integralClosure ℤ ℂ) ∈ P

/-- Residual eigenform extraction at `p = 3` for curves with non-integral `j`-invariant. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    E.«j».den ≠ 1 →
    (¬∃ H : AddSubgroup E.galoisRepresentation.V, Nat.card H = 3 ∧
      ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ x ∈ H, E.galoisRepresentation.ρ σ x ∈ H) →
    (∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → n.Coprime M →
        ∃ c : integralClosure ℤ ℂ, (c : ℂ) = (UpperHalfPlane.qExpansion 1 f).coeff n ∧
          c - (E.LFunction n : integralClosure ℤ ℂ) ∈ P) →
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
      let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧
      (∀ l n : ℕ, l.Prime → 1 ≤ n →
        a (l * n) + (if l ∣ N ∨ ¬l ∣ n then 0 else (l : ℂ) * a (n / l)) = a l * a n) ∧
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((3 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧
      ∃ c : ℕ → integralClosure ℤ ℂ,
        (∀ n : ℕ, 1 ≤ n → (c n : ℂ) = a n) ∧
        ∀ n : ℕ, 1 ≤ n → n.Coprime M → c n - (E.LFunction n : integralClosure ℤ ℂ) ∈ P

/-- Residual eigenform extraction at `p = 5`. -/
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
      let a : ℕ → ℂ := fun n ↦ (UpperHalfPlane.qExpansion 1 f).coeff n
      a 1 = 1 ∧
      (∀ l n : ℕ, l.Prime → 1 ≤ n →
        a (l * n) + (if l ∣ N ∨ ¬l ∣ n then 0 else (l : ℂ) * a (n / l)) = a l * a n) ∧
      ∃ P : Ideal (integralClosure ℤ ℂ), P.IsPrime ∧ ((5 : ℕ) : integralClosure ℤ ℂ) ∈ P ∧
      ∃ M : ℕ, 0 < M ∧
      ∃ c : ℕ → integralClosure ℤ ℂ,
        (∀ n : ℕ, 1 ≤ n → (c n : ℂ) = a n) ∧
        ∀ n : ℕ, 1 ≤ n → n.Coprime M → c n - (E.LFunction n : integralClosure ℤ ℂ) ∈ P

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 h3 E _ p hp hirr hcong
  classical
  rcases hp with rfl | rfl
  · by_cases hj : E.«j».den = 1
    · exact h1 E hj hirr hcong
    · exact h2 E hj hirr hcong
  · exact h3 E hirr hcong

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R3_H2_R1_H2_R1
