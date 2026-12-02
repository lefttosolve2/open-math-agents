import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2
-- Credit: @LiJiaHua1024

/-!
Splits prime-power modularity for the `j = 1728` quartic-twist family
`y^2 = x^3 + A x` (`A ≠ 0`) into four disjoint sign-and-parity regimes on `A`:
- `H1`: positive even `A` (`0 < A` and `Even A`).
- `H2`: positive odd `A` (`0 < A` and `Odd A`).
- `H3`: negative even `A` (`A < 0` and `Even A`).
- `H4`: negative odd `A` (`A < 0` and `Odd A`), isolating odd congruent-number
  twists `y^2 = x^3 - d x`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R2

/-- Prime-power modularity for `y^2 = x^3 + A x` with positive even `A`. -/
def H1 : Prop :=
  ∀ (A : ℤ), A ≠ 0 → 0 < A → Even A →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.«Prime» → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for `y^2 = x^3 + A x` with positive odd `A`. -/
def H2 : Prop :=
  ∀ (A : ℤ), A ≠ 0 → 0 < A → Odd A →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.«Prime» → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for `y^2 = x^3 + A x` with negative even `A`. -/
def H3 : Prop :=
  ∀ (A : ℤ), A ≠ 0 → A < 0 → Even A →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.«Prime» → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for `y^2 = x^3 + A x` with negative odd `A`. -/
def H4 : Prop :=
  ∀ (A : ℤ), A ≠ 0 → A < 0 → Odd A →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.«Prime» → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4.H2 := by
  intro h1 h2 h3 h4 A hA
  rcases lt_or_gt_of_ne hA with hneg | hpos
  · rcases Int.even_or_odd A with heven | hodd
    · exact h3 A hA hneg heven
    · exact h4 A hA hneg hodd
  · rcases Int.even_or_odd A with heven | hodd
    · exact h1 A hA hpos heven
    · exact h2 A hA hpos hodd

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R2
