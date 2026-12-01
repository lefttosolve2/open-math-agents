import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H1
-- Credit: @LiJiaHua1024

/-!
Splits prime-power modularity for the `j = 0` CM family `y^2 = x^3 + B` (`B ≠ 0`) into the
three residue classes of `B` modulo `3`, separating wild ramification at the CM prime `3`
from the two tame cubic-twist classes:
- `H1`: `B % 3 = 0` (wildly ramified at `3`).
- `H2`: `B % 3 = 1` (tame residue class `1 mod 3`).
- `H3`: `B % 3 = 2` (tame residue class `2 mod 3`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H1_R2

/-- Prime-power modularity for `y^2 = x^3 + B` with `B ≠ 0` and `B % 3 = 0`. -/
def H1 : Prop :=
  ∀ (B : ℤ), B ≠ 0 → B % 3 = 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for `y^2 = x^3 + B` with `B ≠ 0` and `B % 3 = 1`. -/
def H2 : Prop :=
  ∀ (B : ℤ), B ≠ 0 → B % 3 = 1 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for `y^2 = x^3 + B` with `B ≠ 0` and `B % 3 = 2`. -/
def H3 : Prop :=
  ∀ (B : ℤ), B ≠ 0 → B % 3 = 2 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, 0, (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4.H1 := by
  intro h1 h2 h3 B hB
  by_cases h0 : B % 3 = 0
  · exact h1 B hB h0
  · by_cases h1' : B % 3 = 1
    · exact h2 B hB h1'
    · exact h3 B hB (by omega)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H1_R2
