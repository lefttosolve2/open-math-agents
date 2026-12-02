import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @LiJiaHua1024

/-!
Split the weight-two `Γ₀(N)` modularity transformation law on vertical lines
`τ = -D/C + i t` across the isometric circle `|C τ + D| = |C| t = 1`:
the interior regime `(C : ℝ) ^ 2 * t ^ 2 ≤ 1` (where `Im(γ τ) ≥ Im(τ)`) and
the exterior regime `1 < (C : ℝ) ^ 2 * t ^ 2` (where `Im(γ τ) < Im(τ)`).
Combining the two level witnesses via `N₁ * N₂` recovers the full vertical-line
transformation law.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R2

/-- Weight-two `Γ₀(N)` vertical-line transformation law inside or on the
isometric circle `(C : ℝ) ^ 2 * t ^ 2 ≤ 1`. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∀ A B C D : ℤ, A * D - B * C = 1 → (N : ℤ) ∣ C → C ≠ 0 →
      ∀ t : ℝ, 0 < t → (C : ℝ) ^ 2 * t ^ 2 ≤ 1 →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.«exp» (2 * Real.pi * Complex.I * n *
          ((((A : ℝ) / (C : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((C : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((C : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.«exp» (2 * Real.pi * Complex.I * n * (((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))

/-- Weight-two `Γ₀(N)` vertical-line transformation law strictly outside the
isometric circle `1 < (C : ℝ) ^ 2 * t ^ 2`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∀ A B C D : ℤ, A * D - B * C = 1 → (N : ℤ) ∣ C → C ≠ 0 →
      ∀ t : ℝ, 0 < t → 1 < (C : ℝ) ^ 2 * t ^ 2 →
        (∑' n : ℕ, (E.LFunction n : ℂ) * Complex.«exp» (2 * Real.pi * Complex.I * n *
          ((((A : ℝ) / (C : ℝ) : ℝ) : ℂ) + Complex.I * ((1 / ((C : ℝ) ^ 2 * t) : ℝ) : ℂ)))) =
          -((((C : ℝ) ^ 2 * t ^ 2 : ℝ)) : ℂ) * ∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.«exp» (2 * Real.pi * Complex.I * n * (((-(D : ℝ) / (C : ℝ) : ℝ) : ℂ) +
              Complex.I * (t : ℂ)))

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2.H2 := by
  intro hin hout E _
  obtain ⟨N₁, hN₁, hE1⟩ := hin E
  obtain ⟨N₂, hN₂, hE2⟩ := hout E
  refine ⟨N₁ * N₂, Nat.mul_pos hN₁ hN₂, ?_⟩
  intro A B C D hdet hdiv hC t ht
  have hdiv1 : (N₁ : ℤ) ∣ C := by
    rw [Nat.cast_mul] at hdiv
    exact dvd_trans (dvd_mul_right (N₁ : ℤ) (N₂ : ℤ)) hdiv
  have hdiv2 : (N₂ : ℤ) ∣ C := by
    rw [Nat.cast_mul] at hdiv
    exact dvd_trans (dvd_mul_left (N₂ : ℤ) (N₁ : ℤ)) hdiv
  rcases le_or_gt ((C : ℝ) ^ 2 * t ^ 2) 1 with hle | hgt
  · exact hE1 A B C D hdet hdiv1 hC t ht hle
  · exact hE2 A B C D hdet hdiv2 hC t ht hgt

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R2_H2_R2
