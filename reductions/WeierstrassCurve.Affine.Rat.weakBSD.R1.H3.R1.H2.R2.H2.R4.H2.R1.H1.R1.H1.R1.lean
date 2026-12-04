import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1.H1
-- Credit: @LiJiaHua1024

/-!
Splits Deuring's character and prime-power Euler factor matching for the
quartic twist into two stages:
- `H1`: Existence of the Hecke character matching the first two Euler coefficients at every prime.
- `H2`: Euler-factor recurrence propagation from prime powers one and two to all higher exponents.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H1_R1

/-- Existence of Deuring's character matching the Euler coefficients at exponents one and two. -/
def H1 : Prop :=
  ∀ (A : ℤ), A ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧
      ∃ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
        let q := Ideal.Quotient.«mk» (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.«toComplex» u.val = 1) ∧
        (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
          χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) ∧
        let b := fun n : ℕ ↦
          (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.«toComplex» z else 0) / 4
        ∀ p : ℕ, p.Prime → b p = (E.LFunction p : ℂ) ∧ b (p ^ 2) = (E.LFunction (p ^ 2) : ℂ)

/-- Propagation of the prime-power Euler coefficient equality from exponents one and two to all higher exponents. -/
def H2 : Prop :=
  ∀ (A : ℤ), A ≠ 0 →
    let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩
    ∀ (m : ℕ), 0 < m → 4 ∣ m →
      ∀ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
        let q := Ideal.Quotient.«mk» (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.«toComplex» u.val = 1) →
        (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
          χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) →
        let b := fun n : ℕ ↦
          (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.«toComplex» z else 0) / 4
        (∀ p : ℕ, p.Prime → b p = (E.LFunction p : ℂ) ∧ b (p ^ 2) = (E.LFunction (p ^ 2) : ℂ)) →
        ∀ p : ℕ, p.Prime → ∀ k : ℕ, 3 ≤ k → b (p ^ k) = (E.LFunction (p ^ k) : ℂ)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1.H1 := by
  intro hbase hrec A hA
  obtain ⟨m, hmpos, hm4, χ, hu, hz, h12⟩ := hbase A hA
  refine ⟨m, hmpos, hm4, χ, hu, hz, ?_⟩
  intro p hp k hk
  have hcases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hcases with rfl | rfl | hk3
  · rw [pow_one]
    exact (h12 p hp).1
  · exact (h12 p hp).2
  · exact hrec A hA m hmpos hm4 χ hu hz h12 p hp k hk3

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1_H1_R1
