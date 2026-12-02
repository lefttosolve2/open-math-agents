import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @LiJiaHua1024

/-!
Split the scalar critical-line test for Gauss-weighted Dirichlet twists of an
elliptic curve by the parity of the Dirichlet character `χ`: even characters
(`χ (-1) = 1`) and odd characters (`χ (-1) = -1`). Since `(-1) * (-1) = 1` in
`ZMod q`, every Dirichlet character takes value `1` or `-1` at `-1`, and taking
the product of the two level witnesses `N₁ * N₂` combines both parity regimes.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R2

open Complex

/-- Scalar critical-line test restricted to even Dirichlet characters (`χ (-1) = 1`). -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ N : ℕ, 0 < N ∧
    ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q, χ (-1) = 1 →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, 3 / 2 < s.«re» →
          F s = (((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
            LSeries (fun n : ℕ ↦ let g := n.gcd q
              (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
        ∀ k : ℕ, (F (1 + (1 / ((k : ℂ) + 1)) * Complex.I)).«re» = 0

/-- Scalar critical-line test restricted to odd Dirichlet characters (`χ (-1) = -1`). -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic], ∃ N : ℕ, 0 < N ∧
    ∀ (q : ℕ) [NeZero q], N ∣ q → ∀ χ : DirichletCharacter ℂ q, χ (-1) = -1 →
      ∃ F : ℂ → ℂ, Differentiable ℂ F ∧
        (∀ s : ℂ, 3 / 2 < s.«re» →
          F s = (((q : ℝ) ^ 2 : ℝ) : ℂ) ^ ((s - 1) / 2) *
            (((2 * Real.pi : ℝ) : ℂ) ^ (-s) * Complex.Gamma s) *
            LSeries (fun n : ℕ ↦ let g := n.gcd q
              (E.LFunction n : ℂ) * (χ.primitiveCharacter⁻¹ ((n / g : ℕ) : ZMod χ.conductor) *
                gaussSum χ (ZMod.stdAddChar.mulShift (g : ZMod q)))) s) ∧
        ∀ k : ℕ, (F (1 + (1 / ((k : ℂ) + 1)) * Complex.I)).«re» = 0

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro heven hodd E _
  obtain ⟨N₁, hN₁, hE1⟩ := heven E
  obtain ⟨N₂, hN₂, hE2⟩ := hodd E
  refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
  intro q _ hq χ
  have hprod : (χ (-1) - 1) * (χ (-1) + 1) = 0 := by
    have hsq : χ (-1) * χ (-1) = 1 := by
      rw [← map_mul, neg_one_mul, neg_neg, map_one]
    linear_combination hsq
  rcases mul_eq_zero.«mp» hprod with h1 | h2
  · exact hE1 q (dvd_trans (dvd_mul_right N₁ N₂) hq) χ (sub_eq_zero.«mp» h1)
  · exact hE2 q (dvd_trans (dvd_mul_left N₂ N₁) hq) χ (eq_neg_of_add_eq_zero_left h2)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R2
