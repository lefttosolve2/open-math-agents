import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H1.R2 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.H2.R2.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits meromorphic continuation with finite nonnegative central order for
minimal short integral models `y^2 = x^3 + A * x + B` without integral roots
into three disjoint arithmetic regimes by `A` and the parity of `B`:
- `H1`: `A = 0` (CM family `y^2 = x^3 + B` with `j = 0`).
- `H2`: `A ≠ 0` and `B % 2 = 0` (non-CM short models with even `B` and wild 2-adic reduction).
- `H3`: `A ≠ 0` and `B % 2 ≠ 0` (non-CM short models with odd `B`).
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H1_R2

open WeierstrassCurve WeierstrassCurve.Affine

/-- Meromorphic continuation with finite nonnegative central order for `A = 0` (`j = 0` CM short models). -/
def H1 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    A = 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d

/-- Meromorphic continuation with finite nonnegative central order for non-CM short models with `A ≠ 0` and even `B`. -/
def H2 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    A ≠ 0 →
    B % 2 = 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d

/-- Meromorphic continuation with finite nonnegative central order for non-CM short models with `A ≠ 0` and odd `B`. -/
def H3 : Prop :=
  ∀ A B : ℤ, 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m : ℤ) ^ 4 ∣ A ∧ (m : ℤ) ^ 6 ∣ B)) →
    (∀ r : ℤ, r ^ 3 + A * r + B ≠ 0) →
    A ≠ 0 →
    B % 2 ≠ 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L ∧
      meromorphicOrderAt L 1 = d

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1.H1 := by
  intro h1 h2 h3 A B hΔ hmin hroot
  by_cases hA : A = 0
  · exact h1 A B hΔ hmin hroot hA
  · by_cases hB : B % 2 = 0
    · exact h2 A B hΔ hmin hroot hA hB
    · exact h3 A B hΔ hmin hroot hA hB

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R1_H1_R2
