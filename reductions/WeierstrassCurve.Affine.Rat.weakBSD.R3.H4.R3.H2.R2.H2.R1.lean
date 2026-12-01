import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R3.H2.R2.H2
-- Credit: @LiJiaHua1024

/-!
Splits prime-power modularity for short integral Weierstrass models `y^2 = x^3 + A * x + B`
into three disjoint arithmetic regimes by vanishing of `A` and `B`:
- `H1`: `A = 0` (CM curves `y^2 = x^3 + B` with `j = 0`).
- `H2`: `A ≠ 0 ∧ B = 0` (CM curves `y^2 = x^3 + A * x` with `j = 1728`).
- `H3`: `A ≠ 0 ∧ B ≠ 0` (general short integral models with `j ∉ {0, 1728}`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1

/-- Prime-power modularity for CM short integral models `y^2 = x^3 + B` (`A = 0`, `j = 0`). -/
def H1 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A = 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for CM short integral models `y^2 = x^3 + A * x` (`A ≠ 0`, `B = 0`, `j = 1728`). -/
def H2 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B = 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for general short integral models `y^2 = x^3 + A * x + B` with `A ≠ 0` and `B ≠ 0`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 → A ≠ 0 → B ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2.H2 := by
  intro hcm0 hcm1728 hgen A B hΔ
  by_cases hA : A = 0
  · exact hcm0 A B hΔ hA
  · by_cases hB : B = 0
    · exact hcm1728 A B hΔ hA hB
    · exact hgen A B hΔ hA hB

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R3_H2_R2_H2_R1
