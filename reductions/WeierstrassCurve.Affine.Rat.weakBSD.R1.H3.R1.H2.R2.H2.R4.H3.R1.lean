import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H3
-- Credit: @LiJiaHua1024

/-! Split prime-power modularity for short integral Weierstrass models
`y² = x³ + A x + B` with `A ≠ 0`, `B ≠ 0`, and `4 A³ + 27 B² ≠ 0` into three
arithmetic regimes according to divisibility of `A` and `B` by the wild prime `3`:

* `H1` (`3 ∤ A`): since `4 A³ + 27 B² ≡ 4 A³ (mod 3)`, these short models have
  good reduction at `3`;
* `H2` (`3 ∣ A` and `3 ∤ B`): wild/additive reduction at `3` with `v₃(4 A³ + 27 B²) = 3`;
* `H3` (`3 ∣ A` and `3 ∣ B`): remaining wild or non-minimal models at `3`. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H3_R1

/-- Prime-power modularity for short integral models with `A ≠ 0`, `B ≠ 0`, and `3 ∤ A`. -/
def H1 : Prop :=
  ∀ (A B : ℤ), A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    ¬ ((3 : ℤ) ∣ A) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for short integral models with `A ≠ 0`, `B ≠ 0`, `3 ∣ A`, and `3 ∤ B`. -/
def H2 : Prop :=
  ∀ (A B : ℤ), A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (3 : ℤ) ∣ A → ¬ ((3 : ℤ) ∣ B) →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

/-- Prime-power modularity for short integral models with `A ≠ 0`, `B ≠ 0`, `3 ∣ A`, and `3 ∣ B`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), A ≠ 0 → B ≠ 0 → 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    (3 : ℤ) ∣ A → (3 : ℤ) ∣ B →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ N : ℕ, 0 < N ∧
      ∃ f : CuspForm ((CongruenceSubgroup.Gamma0 N).«map» (Matrix.SpecialLinearGroup.«mapGL» ℝ)) 2,
        (UpperHalfPlane.qExpansion 1 f).coeff 1 = 1 ∧
        (∀ m n : ℕ, m.Coprime n →
          (UpperHalfPlane.qExpansion 1 f).coeff (m * n) =
            (UpperHalfPlane.qExpansion 1 f).coeff m * (UpperHalfPlane.qExpansion 1 f).coeff n) ∧
        (∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k →
          (UpperHalfPlane.qExpansion 1 f).coeff (p ^ k) = (E.LFunction (p ^ k) : ℂ))

theorem main : H1 → H2 → H3 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4.H3 := by
  intro h1 h2 h3 A B hA hB hΔ
  by_cases h3A : (3 : ℤ) ∣ A
  · by_cases h3B : (3 : ℤ) ∣ B
    · exact h3 A B hA hB hΔ h3A h3B
    · exact h2 A B hA hB hΔ h3A h3B
  · exact h1 A B hA hB hΔ h3A

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H3_R1
